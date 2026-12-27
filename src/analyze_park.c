/* analyze_park.c -- which functions a stackless fiber would transform.

   Stage P0 of stackless parking: the analysis and its report, no codegen.
   A stackless fiber parks by unwinding: each C function between its root
   (a Fiber.new body, or a method named with --park-root) and a park point
   (Fiber.yield, or a method named with --park-seed) spills its live
   locals and returns, and is called again to rebuild its frame when the
   fiber resumes. So every function on such a path has to be transformed,
   and no path may cross code that cannot be: C that calls back into the
   program (a block a runtime method runs), or a call whose targets only
   the run knows (a send by a run-time name, method_missing, instance_exec,
   a Method object).

   The graph's nodes are the program's method scopes, the blocks that are
   emitted as functions of their own (lifted blocks: procs, lambdas, the
   blocks a method keeps, fiber bodies), one node standing for every proc
   a call through a variable may run (PROCS), and one hub per method name
   for calls whose targets are every method of a name. A spliced block's
   calls belong to the function it is spliced into, as its code does.

   --park-report prints, for each root: stackless or not (with the path to
   each blocker), the functions it would transform, and their park-capable
   call sites, against the program's totals. */

#include "analyze_internal.h"
#include "builtin_names.h"
#include "call_plan.h"
#include "repr.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

int g_park_report = 0;
const char *g_park_seeds = NULL;
const char *g_park_roots = NULL;

enum { PK_NONE = 0, PK_PROC, PK_FIBER, PK_ASIDE, PK_RUNTIME };
enum { OP_ANY = 1, OP_NAMES, OP_BLOCK, OP_PROCS };

typedef struct { const char *name; int scope; } PkName;
typedef struct { int site, owner, kind, arg; const char *why; } PkOpaque;

typedef struct {
  Compiler *c;
  const NodeTable *nt;
  const int *par;
  int ns, nb, procs, hub_base, nnames, nv;
  int *blk_of;              /* [nn] BlockNode/LambdaNode id -> lifted block index, else -1 */
  int *blk_node, *blk_call; /* [nb] */
  unsigned char *blk_kind;  /* [nb] PK_* */
  PkName *names;            /* method scopes by name, sorted */
  int *ef, *et, *es, ne, cap;   /* edges: from, to, the call node that makes it */
  unsigned char *ew;        /* the edge comes from a boxed dispatch its class facts do not bound */
  int cur_wide;             /* (set while pk_targets' fallback answer is being added) */
  unsigned char *seed;      /* [nv] holds a park point */
  int *seed_site;           /* [nv] one of them */
  PkOpaque *op; int nop, cop;
  int *roots, nroots, croots;
  int nseed_sites;          /* park-point calls */
  /* proc flow: which lifted blocks each local, parameter and instance
     variable may hold (vunk: also some proc the flow lost), and the pool of
     blocks that went somewhere the flow does not follow */
  char **vkey; int nvar, cvar; int *vhash; int vhcap;
  int **vset; int *vn, *vc; unsigned char *vunk;
  unsigned char *pool;
  int pf_changed;
  int *tbuf, tcap;          /* pk_targets' answer */
  long narrowed, wide;       /* calls whose targets were narrowed by class facts, and left at every method of the name */
} PK;

static void pk_edge(PK *p, int from, int to, int site) {
  if (p->ne == p->cap) {
    p->cap = p->cap ? p->cap * 2 : 1024;
    p->ef = sp_xrealloc(p->ef, sizeof(int) * (size_t)p->cap);
    p->et = sp_xrealloc(p->et, sizeof(int) * (size_t)p->cap);
    p->es = sp_xrealloc(p->es, sizeof(int) * (size_t)p->cap);
    p->ew = sp_xrealloc(p->ew, (size_t)p->cap);
  }
  p->ef[p->ne] = from; p->et[p->ne] = to; p->es[p->ne] = site; p->ew[p->ne] = (unsigned char)p->cur_wide; p->ne++;
}

static void pk_opaque(PK *p, int site, int owner, int kind, int arg, const char *why) {
  if (p->nop == p->cop) { p->cop = p->cop ? p->cop * 2 : 64; p->op = sp_xrealloc(p->op, sizeof(PkOpaque) * (size_t)p->cop); }
  p->op[p->nop++] = (PkOpaque){ site, owner, kind, arg, why };
}

static int pk_name_cmp(const void *a, const void *b) {
  const PkName *x = a, *y = b;
  int r = strcmp(x->name, y->name);
  return r ? r : x->scope - y->scope;
}

/* The run of method scopes named nm: first index, count in *n */
static int pk_names_of(PK *p, const char *nm, int *n) {
  int lo = 0, hi = p->nnames;
  while (lo < hi) { int m = (lo + hi) / 2; if (strcmp(p->names[m].name, nm) < 0) lo = m + 1; else hi = m; }
  int e = lo;
  while (e < p->nnames && !strcmp(p->names[e].name, nm)) e++;
  *n = e - lo;
  return lo;
}

/* An edge to every method named nm, through the name's hub */
static void pk_name_edge(PK *p, int from, const char *nm, int site) {
  int n, first = pk_names_of(p, nm, &n);
  if (n > 0) pk_edge(p, from, p->hub_base + first, site);
}

static const char *pk_const_name(const NodeTable *nt, int n) {
  if (n < 0) return NULL;
  NodeKind k = nt_kind(nt, n);
  if (k == NK_ConstantReadNode) return nt_str(nt, n, "name");
  if (k == NK_ConstantPathNode && nt_ref(nt, n, "parent") < 0) return nt_str(nt, n, "name");
  return NULL;
}

static int pk_in_list(const char *list, const char *nm) {
  if (!list || !nm) return 0;
  size_t ln = strlen(nm);
  for (const char *s = list; *s; ) {
    const char *e = strchr(s, ',');
    size_t l = e ? (size_t)(e - s) : strlen(s);
    if (l == ln && !strncmp(s, nm, l)) return 1;
    if (!e) break;
    s = e + 1;
  }
  return 0;
}

/* The literal name a send, method or define_method names, else NULL */
static const char *pk_literal_arg0(const NodeTable *nt, int call) {
  int args = nt_ref(nt, call, "arguments"), argc = 0;
  const int *av = args >= 0 ? nt_arr(nt, args, "arguments", &argc) : NULL;
  if (argc < 1) return NULL;
  NodeKind k = nt_kind(nt, av[0]);
  if (k == NK_SymbolNode) return nt_str(nt, av[0], "unescaped") ? nt_str(nt, av[0], "unescaped") : nt_str(nt, av[0], "value");
  if (k == NK_StringNode) return nt_str(nt, av[0], "unescaped");
  return NULL;
}

/* What runs a block literal on call `call`: spliced into its caller
   (PK_NONE), a proc the program calls (PK_PROC), a fiber body (PK_FIBER),
   a thread's or another stack's body (PK_ASIDE), or runtime C (PK_RUNTIME) */
static int pk_block_kind(PK *p, int call, int blk) {
  Compiler *c = p->c;
  const NodeTable *nt = p->nt;
  if (c->nscope[blk] != c->nscope[call]) return PK_NONE;   /* a scope of its own (define_method) */
  const char *nm = nt_str(nt, call, "name");
  int recv = nt_ref(nt, call, "receiver");
  const char *rc = pk_const_name(nt, recv);
  if (!nm) return PK_NONE;
  if (rc && sp_streq(rc, "Fiber") && sp_streq(nm, "new")) return PK_FIBER;
  if (rc && (sp_streq(rc, "Thread") || sp_streq(rc, "Enumerator") || sp_streq(rc, "Ractor"))) return PK_ASIDE;
  if (recv < 0 && (sp_streq(nm, "proc") || sp_streq(nm, "lambda"))) return PK_PROC;
  if (rc && sp_streq(rc, "Proc") && sp_streq(nm, "new")) return PK_PROC;
  if (recv < 0 && (sp_streq(nm, "trap") || sp_streq(nm, "at_exit"))) return PK_ASIDE;
  if (rc && sp_streq(rc, "Signal") && sp_streq(nm, "trap")) return PK_ASIDE;
  if (!a_block_is_lifted(c, call)) return PK_NONE;
  int tg[CPT_MAX];
  if (cplan_entries(c, call, tg, CPT_MAX) != 0) return PK_PROC;   /* (CPT_UNKNOWN: program methods may take it) */
  if (recv >= 0 && is_method_block_call(nm)) return PK_PROC;
  /* A block on a builtin's call is lowered to a loop in the caller (codegen_iter.c and the per-class
     emitters) unless the runtime calls it back from C: a comparator, a Hash's default proc, a finalizer.
     (a_block_is_lifted answers for its captures, which are cells either way.) P2's codegen asserts this. */
  if (sp_streq(nm, "sort") || sp_streq(nm, "sort!") || sp_streq(nm, "define_finalizer") ||
      (rc && sp_streq(rc, "Hash") && sp_streq(nm, "new")) || sp_streq(nm, "default_proc=") ||
      sp_streq(nm, "each_object"))
    return PK_RUNTIME;
  return PK_NONE;
}

/* The function a node's code is emitted in: the innermost lifted block
   around it, else its scope */
static int pk_owner(PK *p, int n) {
  for (int q = p->par[n], d = 0; q >= 0 && d < 10000; q = p->par[q], d++) {
    NodeKind k = nt_kind(p->nt, q);
    if (k == NK_DefNode || k == NK_ClassNode || k == NK_ModuleNode || k == NK_SingletonClassNode) break;
    if (p->blk_of[q] >= 0) return p->ns + p->blk_of[q];
  }
  int s = p->c->nscope[n];
  return s >= 0 && s < p->ns ? s : -1;
}

static int pk_is_fiber_yield(const NodeTable *nt, int n) {
  const char *nm = nt_str(nt, n, "name");
  const char *rc = pk_const_name(nt, nt_ref(nt, n, "receiver"));
  return nm && rc && sp_streq(rc, "Fiber") && sp_streq(nm, "yield");
}

/* Is scope s a function of its own in the C (not spliced into callers)? */
static int pk_scope_is_fn(Compiler *c, int s) {
  const Scope *m = &c->scopes[s];
  if (m->yields && !m->is_lowered_yield && !m->is_proc_form) return 0;
  return 1;
}

static void pk_scope_label(PK *p, int s, char *buf, size_t cap) {
  Compiler *c = p->c;
  const Scope *m = &c->scopes[s];
  const char *nm = m->name ? m->name : "(main)";
  if (m->class_id >= 0 && m->class_id < c->nclasses && m->class_id != c->toplevel_class)
    snprintf(buf, cap, "%s%s%s", class_ruby_name(c, m->class_id), m->is_cmethod ? "." : "#", nm);
  else snprintf(buf, cap, "%s", nm);
}

static void pk_site(PK *p, int n, char *buf, size_t cap) {
  int line = (int)nt_int(p->nt, n, "node_line", 0);
  const char *file = nt_file_path(p->nt, (int)nt_int(p->nt, n, "node_file", 0));
  if (!file || !*file) file = p->nt->source_file ? p->nt->source_file : "?";
  const char *base = strrchr(file, '/');
  /* (the last two path parts: enough to find it, short enough to read) */
  if (base && base > file) { const char *b2 = base - 1; while (b2 > file && *b2 != '/') b2--; base = *b2 == '/' ? b2 + 1 : b2; }
  else base = file;
  snprintf(buf, cap, "%s:%d", base, line);
}

static void pk_label(PK *p, int v, char *buf, size_t cap) {
  if (v < p->ns) { pk_scope_label(p, v, buf, cap); return; }
  if (v == p->procs) { snprintf(buf, cap, "(any proc called through a variable)"); return; }
  if (v >= p->hub_base) { snprintf(buf, cap, "(every method named %s)", p->names[v - p->hub_base].name); return; }
  int b = v - p->ns;
  char own[256], at[256];
  int o = p->c->nscope[p->blk_node[b]];
  if (o >= 0 && o < p->ns) pk_scope_label(p, o, own, sizeof own); else snprintf(own, sizeof own, "?");
  pk_site(p, p->blk_node[b], at, sizeof at);
  snprintf(buf, cap, "%s in %s (%s)", p->blk_kind[b] == PK_FIBER ? "fiber body" : "block", own, at);
}

static int pk_is_fn_node(PK *p, int v) {
  if (v < p->ns) return p->c->scopes[v].reachable && pk_scope_is_fn(p->c, v);
  return v < p->procs;   /* a lifted block */
}


/* ---- proc flow ---------------------------------------------------------- */
enum { SRC_NONE = 0, SRC_VAR, SRC_BLOCK, SRC_UNK };
typedef struct { int kind, v; } PkSrc;

static unsigned pk_hash(const char *s) { unsigned h = 2166136261u; while (*s) { h ^= (unsigned char)*s++; h *= 16777619u; } return h; }

static int pk_var(PK *p, char kind, int owner, const char *name) {
  char key[512];
  snprintf(key, sizeof key, "%c%d:%s", kind, owner, name ? name : "");
  if (!p->vhcap) { p->vhcap = 4096; p->vhash = sp_xmalloc(sizeof(int) * (size_t)p->vhcap); for (int i = 0; i < p->vhcap; i++) p->vhash[i] = -1; }
  unsigned h = pk_hash(key);
  for (unsigned i = h % (unsigned)p->vhcap; ; i = (i + 1) % (unsigned)p->vhcap) {
    int v = p->vhash[i];
    if (v < 0) {
      if (p->nvar == p->cvar) {
        p->cvar = p->cvar ? p->cvar * 2 : 256;
        p->vkey = sp_xrealloc(p->vkey, sizeof(char *) * (size_t)p->cvar);
        p->vset = sp_xrealloc(p->vset, sizeof(int *) * (size_t)p->cvar);
        p->vn = sp_xrealloc(p->vn, sizeof(int) * (size_t)p->cvar);
        p->vc = sp_xrealloc(p->vc, sizeof(int) * (size_t)p->cvar);
        p->vunk = sp_xrealloc(p->vunk, (size_t)p->cvar);
      }
      v = p->nvar++;
      p->vkey[v] = sp_xmalloc(strlen(key) + 1); strcpy(p->vkey[v], key);
      p->vset[v] = NULL; p->vn[v] = 0; p->vc[v] = 0; p->vunk[v] = 0;
      p->vhash[i] = v;
      if (p->nvar * 2 > p->vhcap) {   /* grow and rehash */
        int nc = p->vhcap * 2; int *nh = sp_xmalloc(sizeof(int) * (size_t)nc);
        for (int j = 0; j < nc; j++) nh[j] = -1;
        for (int w = 0; w < p->nvar; w++) {
          unsigned j = pk_hash(p->vkey[w]) % (unsigned)nc;
          while (nh[j] >= 0) j = (j + 1) % (unsigned)nc;
          nh[j] = w;
        }
        free(p->vhash); p->vhash = nh; p->vhcap = nc;
      }
      return v;
    }
    if (!strcmp(p->vkey[v], key)) return v;
  }
}

static int pk_set_add(PK *p, int v, int b) {
  for (int i = 0; i < p->vn[v]; i++) if (p->vset[v][i] == b) return 0;
  SP_VEC_ENSURE(p->vset[v], p->vc[v], p->vn[v] + 1, 4);
  p->vset[v][p->vn[v]++] = b;
  return 1;
}

/* The procs node n's value may be */
static PkSrc pk_src(PK *p, int n) {
  const NodeTable *nt = p->nt;
  Compiler *c = p->c;
  PkSrc r = { SRC_NONE, 0 };
  if (n < 0) return r;
  NodeKind k = nt_kind(nt, n);
  if (k == NK_ParenthesesNode) {
    int body = nt_ref(nt, n, "body"), bc = 0;
    const int *bs = body >= 0 && nt_kind(nt, body) == NK_StatementsNode ? nt_arr(nt, body, "body", &bc) : NULL;
    return bc > 0 ? pk_src(p, bs[bc - 1]) : r;
  }
  if (k == NK_LocalVariableReadNode) { r.kind = SRC_VAR; r.v = pk_var(p, 'L', c->nscope[n], nt_str(nt, n, "name")); return r; }
  if (k == NK_InstanceVariableReadNode) { r.kind = SRC_VAR; r.v = pk_var(p, 'I', 0, nt_str(nt, n, "name")); return r; }
  if (k == NK_LambdaNode && p->blk_of[n] >= 0) { r.kind = SRC_BLOCK; r.v = p->blk_of[n]; return r; }
  if (k == NK_CallNode) {
    const char *nm = nt_str(nt, n, "name");
    int blk = nt_ref(nt, n, "block"), recv = nt_ref(nt, n, "receiver");
    const char *rc = pk_const_name(nt, recv);
    if (nm && blk >= 0 && p->blk_of[blk] >= 0 &&
        ((recv < 0 && (sp_streq(nm, "proc") || sp_streq(nm, "lambda"))) || (rc && sp_streq(rc, "Proc") && sp_streq(nm, "new")))) {
      r.kind = SRC_BLOCK; r.v = p->blk_of[blk]; return r;
    }
  }
  if (k == NK_CallNode || k == NK_ConstantReadNode || k == NK_GlobalVariableReadNode || k == NK_ClassVariableReadNode ||
      k == NK_IfNode || k == NK_OrNode || k == NK_AndNode || k == NK_YieldNode) {
    if (infer_type(c, n) == TY_PROC) r.kind = SRC_UNK;
  }
  return r;
}

static void pk_flow(PK *p, int v, PkSrc s) {
  if (s.kind == SRC_BLOCK) p->pf_changed |= pk_set_add(p, v, s.v);
  else if (s.kind == SRC_UNK) { if (!p->vunk[v]) { p->vunk[v] = 1; p->pf_changed = 1; } }
  else if (s.kind == SRC_VAR && s.v != v) {
    for (int i = 0; i < p->vn[s.v]; i++) p->pf_changed |= pk_set_add(p, v, p->vset[s.v][i]);
    if (p->vunk[s.v] && !p->vunk[v]) { p->vunk[v] = 1; p->pf_changed = 1; }
  }
}

static void pk_escape(PK *p, PkSrc s) {
  if (s.kind == SRC_BLOCK) { if (!p->pool[s.v]) { p->pool[s.v] = 1; p->pf_changed = 1; } }
  else if (s.kind == SRC_VAR)
    for (int i = 0; i < p->vn[s.v]; i++) if (!p->pool[p->vset[s.v][i]]) { p->pool[p->vset[s.v][i]] = 1; p->pf_changed = 1; }
}

/* The user methods call n may enter, as its emitted code names them
   (cplan_emitted_targets: a boxed receiver's dispatch arms, bounded by its
   class facts), or where that is not listed, every method of the names it
   is bound by that the receiver's class facts do not rule out
   (cplan_value_may_reach). In p->tbuf; the count, 0 for a builtin's call. */
static int pk_targets(PK *p, int n) {
  if (p->tcap < CPT_MAX) { p->tcap = CPT_MAX * 4; p->tbuf = sp_xrealloc(p->tbuf, sizeof(int) * (size_t)p->tcap); }
  int cnt = cplan_emitted_targets(p->c, n, p->tbuf, CPT_MAX);
  p->cur_wide = 0;
  if (cnt >= 0) return cnt;
  p->cur_wide = 1;
  const char *bn[2];
  int nb2 = cplan_entries_bound_names(p->c, n, bn), k = 0;
  CplanValueArms arms; arms.call = -1;
  for (int i = 0; i < nb2; i++) {
    int m, f = pk_names_of(p, bn[i], &m);
    for (int j = 0; j < m; j++) {
      int mi = p->names[f + j].scope;
      if (nt_kind(p->nt, n) == NK_CallNode && !cplan_value_may_reach(p->c, n, mi, &arms)) continue;
      if (k == p->tcap) { p->tcap *= 2; p->tbuf = sp_xrealloc(p->tbuf, sizeof(int) * (size_t)p->tcap); }
      p->tbuf[k++] = mi;
    }
  }
  return k;
}
static int pk_call_targets(PK *p, int n, int *tg, int cap) {
  int cnt = pk_targets(p, n);
  if (cnt > cap) cnt = cap;
  memcpy(tg, p->tbuf, sizeof(int) * (size_t)(cnt > 0 ? cnt : 0));
  return cnt;
}

/* Is the proc-valued node n consumed where the flow follows it? */
static int pk_followed(PK *p, int n) {
  const NodeTable *nt = p->nt;
  int q = p->par[n];
  if (q < 0) return 0;
  NodeKind qk = nt_kind(nt, q);
  if (qk == NK_ParenthesesNode) return 1;   /* (its value is the parentheses', followed there) */
  if (qk == NK_LocalVariableWriteNode || qk == NK_InstanceVariableWriteNode ||
      qk == NK_LocalVariableOrWriteNode || qk == NK_InstanceVariableOrWriteNode) return nt_ref(nt, q, "value") == n;
  if (qk == NK_CallNode && nt_ref(nt, q, "receiver") == n) return 1;   /* a method of the proc's own: call, arity */
  if (qk == NK_ArgumentsNode || qk == NK_BlockArgumentNode) {
    int call = qk == NK_ArgumentsNode ? p->par[q] : p->par[q];
    if (call < 0 || nt_kind(nt, call) != NK_CallNode) return 0;
    int tg[CPT_MAX];
    return pk_call_targets(p, call, tg, CPT_MAX) > 0;
  }
  if (qk == NK_StatementsNode) {
    int bc = 0;
    const int *bs = nt_arr(nt, q, "body", &bc);
    return bc > 0 && bs[bc - 1] != n;   /* a discarded value; a last one is the body's value */
  }
  if (qk == NK_IfNode || qk == NK_UnlessNode || qk == NK_WhileNode || qk == NK_UntilNode)
    return nt_ref(nt, q, "predicate") == n;
  return 0;
}

static void pk_procflow(PK *p) {
  Compiler *c = p->c;
  const NodeTable *nt = p->nt;
  int nn = nt->count;
  p->pool = sp_xcalloc((size_t)p->nb + 1, 1);
  /* a literal block on a proc's own call is a side channel the flow does not follow */
  for (int b = 0; b < p->nb; b++) {
    int call = p->blk_call[b];
    if (p->blk_kind[b] == PK_PROC && call >= 0 && nt_kind(nt, call) == NK_CallNode && nt_ref(nt, call, "receiver") >= 0 &&
        is_method_block_call(nt_str(nt, call, "name") ? nt_str(nt, call, "name") : ""))
      p->pool[b] = 1;
  }
  for (int round = 0; round < 64; round++) {
    p->pf_changed = 0;
    for (int n = 0; n < nn; n++) {
      NodeKind k = nt_kind(nt, n);
      if (c->nscope[n] < 0) continue;
      if (k == NK_LocalVariableWriteNode || k == NK_LocalVariableOrWriteNode) {
        PkSrc s = pk_src(p, nt_ref(nt, n, "value"));
        if (s.kind) pk_flow(p, pk_var(p, 'L', c->nscope[n], nt_str(nt, n, "name")), s);
      }
      else if (k == NK_InstanceVariableWriteNode || k == NK_InstanceVariableOrWriteNode) {
        PkSrc s = pk_src(p, nt_ref(nt, n, "value"));
        if (s.kind) pk_flow(p, pk_var(p, 'I', 0, nt_str(nt, n, "name")), s);
      }
      else if (k == NK_CallNode) {
        int tg[CPT_MAX], cnt = -1;
        int args = nt_ref(nt, n, "arguments"), argc = 0, blk = nt_ref(nt, n, "block");
        const int *av = args >= 0 ? nt_arr(nt, args, "arguments", &argc) : NULL;
        int any = blk >= 0;
        for (int i = 0; i < argc && !any; i++) if (pk_src(p, av[i]).kind) any = 1;
        if (!any) goto esc;
        cnt = pk_call_targets(p, n, tg, CPT_MAX);
        for (int t = 0; t < cnt; t++) {
          const Scope *m = &c->scopes[tg[t]];
          for (int i = 0; i < argc && i < m->nparams; i++) {
            PkSrc s = pk_src(p, av[i]);
            if (s.kind && m->pnames[i]) pk_flow(p, pk_var(p, 'L', tg[t], m->pnames[i]), s);
          }
          if (blk >= 0 && m->blk_param && m->blk_param[0]) {
            PkSrc s = { SRC_NONE, 0 };
            if (nt_kind(nt, blk) == NK_BlockNode) { if (p->blk_of[blk] >= 0) { s.kind = SRC_BLOCK; s.v = p->blk_of[blk]; } }
            else s = pk_src(p, nt_ref(nt, blk, "expression"));
            if (s.kind) pk_flow(p, pk_var(p, 'L', tg[t], m->blk_param), s);
          }
        }
      }
    esc:
      /* a proc that goes where the flow does not follow joins the pool */
      if (k == NK_LocalVariableReadNode || k == NK_InstanceVariableReadNode || k == NK_LambdaNode || k == NK_CallNode) {
        PkSrc s = pk_src(p, n);
        if ((s.kind == SRC_VAR && p->vn[s.v] > 0) || s.kind == SRC_BLOCK) if (!pk_followed(p, n)) pk_escape(p, s);
      }
    }
    if (!p->pf_changed) break;
  }
  /* a lifted proc literal no tracked place received: its call went where the flow does not follow */
  unsigned char *held = sp_xcalloc((size_t)p->nb + 1, 1);
  for (int v = 0; v < p->nvar; v++) for (int i = 0; i < p->vn[v]; i++) held[p->vset[v][i]] = 1;
  for (int b = 0; b < p->nb; b++)
    if (p->blk_kind[b] == PK_PROC && !held[b] && !p->pool[b]) {
      int call = p->blk_call[b];
      /* (a block on a user method that keeps it in &blk is held there; one the method never names is spliced) */
      int tg[CPT_MAX];
      if (call >= 0 && nt_kind(nt, call) == NK_CallNode && pk_call_targets(p, call, tg, CPT_MAX) > 0) continue;
      if (nt_kind(nt, p->blk_node[b]) == NK_LambdaNode || call >= 0) {
        int at = nt_kind(nt, p->blk_node[b]) == NK_LambdaNode ? p->blk_node[b] : call;
        if (!pk_followed(p, at)) p->pool[b] = 1;
      }
    }
  free(held);
}

static void pk_build(PK *p) {
  Compiler *c = p->c;
  const NodeTable *nt = p->nt;
  int nn = nt->count;
  /* method scopes by name */
  p->names = sp_xmalloc(sizeof(PkName) * ((size_t)p->ns + 1));
  for (int s = 0; s < p->ns; s++)
    if (c->scopes[s].name && c->scopes[s].def_node >= 0) p->names[p->nnames++] = (PkName){ c->scopes[s].name, s };
  qsort(p->names, (size_t)p->nnames, sizeof(PkName), pk_name_cmp);
  /* lifted blocks */
  p->blk_of = sp_xmalloc(sizeof(int) * ((size_t)nn + 1));
  for (int i = 0; i < nn; i++) p->blk_of[i] = -1;
  int cb = 64;
  p->blk_node = sp_xmalloc(sizeof(int) * (size_t)cb);
  p->blk_call = sp_xmalloc(sizeof(int) * (size_t)cb);
  p->blk_kind = sp_xmalloc((size_t)cb);
  for (int n = 0; n < nn; n++) {
    NodeKind k = nt_kind(nt, n);
    int kind = PK_NONE, call = -1;
    if (k == NK_LambdaNode) kind = PK_PROC;
    else if (k == NK_BlockNode) {
      call = p->par[n];
      if (call < 0 || !(nt_kind(nt, call) == NK_CallNode || nt_is_super_kind(nt_kind(nt, call))) ||
          nt_ref(nt, call, "block") != n)
        continue;
      if (nt_kind(nt, call) != NK_CallNode) kind = a_block_is_lifted(c, call) ? PK_PROC : PK_NONE;
      else kind = pk_block_kind(p, call, n);
    }
    if (kind == PK_NONE || c->nscope[n] < 0) continue;
    if (p->nb == cb) {
      cb *= 2;
      p->blk_node = sp_xrealloc(p->blk_node, sizeof(int) * (size_t)cb);
      p->blk_call = sp_xrealloc(p->blk_call, sizeof(int) * (size_t)cb);
      p->blk_kind = sp_xrealloc(p->blk_kind, (size_t)cb);
    }
    p->blk_of[n] = p->nb;
    p->blk_node[p->nb] = n; p->blk_call[p->nb] = call; p->blk_kind[p->nb] = (unsigned char)kind;
    p->nb++;
  }
  p->procs = p->ns + p->nb;
  p->hub_base = p->procs + 1;
  p->nv = p->hub_base + p->nnames;
  p->seed = sp_xcalloc((size_t)p->nv + 1, 1);
  p->seed_site = sp_xcalloc((size_t)p->nv + 1, sizeof(int));
  /* hubs: one edge to each method of the name */
  for (int i = 0; i < p->nnames; i++) pk_edge(p, p->hub_base + i, p->names[i].scope, -1);
  /* PROCS: the procs a call the flow cannot follow may run (the pool) */
  pk_procflow(p);
  for (int b = 0; b < p->nb; b++) if (p->blk_kind[b] == PK_PROC && p->pool[b]) pk_edge(p, p->procs, p->ns + b, -1);

  for (int n = 0; n < nn; n++) {
    NodeKind k = nt_kind(nt, n);
    p->cur_wide = 0;
    if (k == NK_YieldNode) {
      int s = c->nscope[n], from = pk_owner(p, n);
      if (from < 0 || s < 0 || s >= p->ns) continue;
      if (c->scopes[s].is_lowered_yield || c->scopes[s].is_proc_form) {
        const char *bp = c->scopes[s].blk_param;
        int v = bp && bp[0] ? pk_var(p, 'L', s, bp) : -1;
        if (v >= 0) for (int i = 0; i < p->vn[v]; i++) pk_edge(p, from, p->ns + p->vset[v][i], n);
        if (v < 0 || p->vunk[v] || p->vn[v] == 0) pk_edge(p, from, p->procs, n);
      }
      continue;
    }
    if (nt_is_super_kind(k)) {
      int from = pk_owner(p, n);
      if (from < 0 || cplan_core_hook(c, n)) continue;
      int cnt = pk_targets(p, n);
      for (int i = 0; i < cnt; i++) pk_edge(p, from, p->tbuf[i], n);
      continue;
    }
    if (k != NK_CallNode) continue;
    int from = pk_owner(p, n);
    if (from < 0) continue;
    const char *nm = nt_str(nt, n, "name");
    if (!nm) continue;
    int recv = nt_ref(nt, n, "receiver");
    if (pk_is_fiber_yield(nt, n) || pk_in_list(g_park_seeds, nm)) {
      p->nseed_sites++;
      if (!p->seed[from]) { p->seed[from] = 1; p->seed_site[from] = n; }
      if (pk_is_fiber_yield(nt, n)) continue;
    }
    int blk = nt_ref(nt, n, "block");
    /* calls whose targets only the run knows */
    if (is_send_family(nm)) {
      const char *ln = pk_literal_arg0(nt, n);
      if (ln) pk_name_edge(p, from, ln, n);
      else pk_opaque(p, n, from, OP_ANY, 0, "a send by a run-time name");
      continue;
    }
    if ((sp_streq(nm, "method") || sp_streq(nm, "public_method")) && recv < 0) {
      const char *ln = pk_literal_arg0(nt, n);
      if (ln) { int cnt0; pk_names_of(p, ln, &cnt0); if (cnt0) pk_opaque(p, n, from, OP_NAMES, pk_names_of(p, ln, &cnt0), "a Method object"); }
      else pk_opaque(p, n, from, OP_ANY, 0, "a Method object by a run-time name");
      continue;
    }
    if (sp_streq(nm, "instance_exec") || sp_streq(nm, "instance_eval") || sp_streq(nm, "class_exec") ||
        sp_streq(nm, "class_eval") || sp_streq(nm, "module_exec") || sp_streq(nm, "module_eval")) {
      /* opaque to whatever block it runs: blocks only if one of them may park */
      if (blk >= 0 && nt_kind(nt, blk) == NK_BlockNode) {
        if (p->blk_of[blk] >= 0) pk_opaque(p, n, from, OP_BLOCK, p->ns + p->blk_of[blk], "instance_exec/eval of a block");
      }
      else if (blk >= 0) {
        PkSrc ps = pk_src(p, nt_ref(nt, blk, "expression"));
        if (ps.kind == SRC_VAR) {
          for (int i = 0; i < p->vn[ps.v]; i++) pk_opaque(p, n, from, OP_BLOCK, p->ns + p->vset[ps.v][i], "instance_exec/eval of a proc");
          if (p->vunk[ps.v] || p->vn[ps.v] == 0) pk_opaque(p, n, from, OP_PROCS, 0, "instance_exec/eval of a proc");
        }
        else if (ps.kind == SRC_BLOCK) pk_opaque(p, n, from, OP_BLOCK, p->ns + ps.v, "instance_exec/eval of a proc");
        else pk_opaque(p, n, from, OP_PROCS, 0, "instance_exec/eval of a proc");
      }
      else pk_opaque(p, n, from, OP_ANY, 0, "instance_eval of a string");
      continue;
    }
    if (sp_streq(nm, "define_method") || sp_streq(nm, "define_singleton_method")) continue;
    /* a proc or a Method called through a value */
    if (recv >= 0 && is_call_alias(nm)) {
      TyKind rt = infer_type(c, recv);
      if (rt == TY_PROC) {
        PkSrc ps = pk_src(p, recv);
        if (ps.kind == SRC_BLOCK) pk_edge(p, from, p->ns + ps.v, n);
        else if (ps.kind == SRC_VAR) {
          for (int i = 0; i < p->vn[ps.v]; i++) pk_edge(p, from, p->ns + p->vset[ps.v][i], n);
          if (p->vunk[ps.v] || p->vn[ps.v] == 0) pk_edge(p, from, p->procs, n);
        }
        else pk_edge(p, from, p->procs, n);
        continue;
      }
      if (rt == TY_METHOD) { pk_opaque(p, n, from, OP_ANY, 0, "a Method object's call"); continue; }
    }
    /* a block handed on by value (&blk): whatever takes it may call it */
    int nonlit = blk >= 0 && nt_kind(nt, blk) != NK_BlockNode;
    int tg[CPT_MAX], cnt = pk_call_targets(p, n, tg, CPT_MAX);
    if (nonlit) {
      PkSrc ps = pk_src(p, nt_ref(nt, blk, "expression"));
      int spliced = 0;
      for (int i = 0; i < cnt; i++) spliced |= !pk_scope_is_fn(c, tg[i]);
      if (cnt == 0 || spliced || cnt < 0) {
        /* (run by runtime C, or at the spliced yield in this function) */
        if (ps.kind == SRC_VAR) {
          for (int i = 0; i < p->vn[ps.v]; i++) {
            if (cnt == 0) pk_opaque(p, n, from, OP_BLOCK, p->ns + p->vset[ps.v][i], "a proc handed to a runtime method");
            else pk_edge(p, from, p->ns + p->vset[ps.v][i], n);
          }
          if (p->vunk[ps.v] || p->vn[ps.v] == 0) {
            if (cnt == 0) pk_opaque(p, n, from, OP_PROCS, 0, "a proc handed to a runtime method");
            else pk_edge(p, from, p->procs, n);
          }
        }
        else if (ps.kind == SRC_BLOCK) {
          if (cnt == 0) pk_opaque(p, n, from, OP_BLOCK, p->ns + ps.v, "a proc handed to a runtime method");
          else pk_edge(p, from, p->ns + ps.v, n);
        }
        else if (cnt == 0) pk_opaque(p, n, from, OP_PROCS, 0, "a proc handed to a runtime method");
        else pk_edge(p, from, p->procs, n);
      }
    }
    p->cur_wide = 0;
    if (blk >= 0 && nt_kind(nt, blk) == NK_BlockNode && p->blk_of[blk] >= 0 && p->blk_kind[p->blk_of[blk]] == PK_RUNTIME)
      pk_opaque(p, n, from, OP_BLOCK, p->ns + p->blk_of[blk], "a block runtime C runs");
    CallPlan pl = cplan_user(c, n);
    if (pl.via == UC_SEND_BLIND || pl.method_call) {
      pk_opaque(p, n, from, OP_ANY, 0, pl.method_call ? "a Method object's call" : "a send on a boxed receiver");
      continue;
    }
    /* (by_name: a switch the program carries over every class with a class method of the name) */
    if (pl.by_name) { int all = pk_targets(p, n); for (int i = 0; i < all; i++) pk_edge(p, from, p->tbuf[i], n); continue; }
    if (cplan_missing(c, n, NULL, 0, NULL) != CM_NONE) {
      int mm;
      pk_names_of(p, "method_missing", &mm);
      if (mm) pk_opaque(p, n, from, OP_NAMES, pk_names_of(p, "method_missing", &mm), "method_missing");
    }
    { int all = pk_targets(p, n);
      /* (a dispatch on a boxed receiver with more than one arm: its arms are what its class facts leave open) */
      if (all > 1 && recv >= 0 && repr_of(c, recv).kind == RK_BOXED) p->cur_wide = 1;
      for (int i = 0; i < all; i++) pk_edge(p, from, p->tbuf[i], n); }
  }
  /* roots: fiber bodies, and the methods --park-root names */
  for (int b = 0; b < p->nb; b++)
    if (p->blk_kind[b] == PK_FIBER) {
      if (p->nroots == p->croots) { p->croots = p->croots ? p->croots * 2 : 16; p->roots = sp_xrealloc(p->roots, sizeof(int) * (size_t)p->croots); }
      p->roots[p->nroots++] = p->ns + b;
    }
  if (g_park_roots)
    for (int s = 0; s < p->ns; s++) {
      if (!c->scopes[s].name) continue;
      char lab[512];
      pk_scope_label(p, s, lab, sizeof lab);
      if (!pk_in_list(g_park_roots, lab) && !pk_in_list(g_park_roots, c->scopes[s].name)) continue;
      if (p->nroots == p->croots) { p->croots = p->croots ? p->croots * 2 : 16; p->roots = sp_xrealloc(p->roots, sizeof(int) * (size_t)p->croots); }
      p->roots[p->nroots++] = s;
    }
}

/* CSR adjacency of the edges, forward or reversed */
static void pk_csr(PK *p, int rev, int **off_out, int **adj_out, int **eid_out) {
  int *off = sp_xcalloc((size_t)p->nv + 2, sizeof(int));
  int *adj = sp_xmalloc(sizeof(int) * ((size_t)p->ne + 1));
  int *eid = sp_xmalloc(sizeof(int) * ((size_t)p->ne + 1));
  for (int e = 0; e < p->ne; e++) off[(rev ? p->et[e] : p->ef[e]) + 1]++;
  for (int v = 0; v < p->nv; v++) off[v + 1] += off[v];
  int *fill = sp_xcalloc((size_t)p->nv + 1, sizeof(int));
  for (int e = 0; e < p->ne; e++) {
    int a = rev ? p->et[e] : p->ef[e], b = rev ? p->ef[e] : p->et[e];
    int at = off[a] + fill[a]++;
    adj[at] = b; eid[at] = e;
  }
  free(fill);
  *off_out = off; *adj_out = adj; *eid_out = eid;
}

static void pk_print_path(PK *p, const int *pe, int to, FILE *out) {
  int chain[64], n = 0;
  for (int v = to; v >= 0 && n < 64; ) {
    int e = pe[v];
    if (e < 0) break;
    chain[n++] = e;
    v = p->ef[e];
  }
  for (int i = n - 1; i >= 0; i--) {
    int e = chain[i];
    if (p->ef[e] >= p->hub_base || p->ef[e] == p->procs) continue;   /* (a hub's or PROCS' fan-out: shown by its target) */
    char a[512], b[512], at[256];
    pk_label(p, p->ef[e], a, sizeof a);
    pk_label(p, p->et[e], b, sizeof b);
    if (p->es[e] >= 0) pk_site(p, p->es[e], at, sizeof at); else snprintf(at, sizeof at, "-");
    fprintf(out, "      %s -> %s  (%s)\n", a, b, at);
  }
}

void an_park_facts(Compiler *c) {
  if (!g_park_report) return;
  PK p;
  memset(&p, 0, sizeof p);
  p.c = c;
  p.nt = c->nt;
  p.par = comp_parent_map(c);
  p.ns = c->nscopes;
  pk_build(&p);
  FILE *out = stderr;
  int *roff, *radj, *reid, *off, *adj, *eid;
  pk_csr(&p, 1, &roff, &radj, &reid);
  pk_csr(&p, 0, &off, &adj, &eid);
  /* may park: every node from which a park point is reachable */
  unsigned char *mp = sp_xcalloc((size_t)p.nv + 1, 1);
  int *q = sp_xmalloc(sizeof(int) * ((size_t)p.nv + 1)), qh = 0, qt = 0, nseeds = 0;
  for (int v = 0; v < p.nv; v++) if (p.seed[v]) { mp[v] = 1; q[qt++] = v; nseeds++; }
  while (qh < qt) {
    int v = q[qh++];
    for (int k = roff[v]; k < roff[v + 1]; k++) if (!mp[radj[k]]) { mp[radj[k]] = 1; q[qt++] = radj[k]; }
  }
  int any_mp = nseeds > 0;
  /* program totals */
  int nfn = 0, nfn_mp = 0, nfn_blk = 0;
  for (int v = 0; v < p.procs; v++) if (pk_is_fn_node(&p, v)) { nfn++; if (v >= p.ns) nfn_blk++; if (mp[v]) nfn_mp++; }
  /* the nodes each function emits (a proxy for its code), counted by owner */
  int nn = p.nt->count;
  int *own = sp_xmalloc(sizeof(int) * ((size_t)nn + 1));
  long *nodes_of = sp_xcalloc((size_t)p.procs + 1, sizeof(long)), nodes_all = 0;
  for (int n = 0; n < nn; n++) {
    own[n] = c->nscope[n] >= 0 ? pk_owner(&p, n) : -1;
    if (own[n] >= 0 && own[n] < p.procs && pk_is_fn_node(&p, own[n])) { nodes_of[own[n]]++; nodes_all++; }
  }
  fprintf(out, "park-report: %d functions (%d of them lifted blocks), %d park points in %d functions, %d functions may park\n",
          nfn, nfn_blk, p.nseed_sites, nseeds, nfn_mp);
  if (!p.nroots) fprintf(out, "park-report: no roots (no Fiber.new, nothing named by --park-root)\n");
  unsigned char *reach = sp_xmalloc((size_t)p.nv + 1);
  int *pe = sp_xmalloc(sizeof(int) * ((size_t)p.nv + 1));
  for (int r = 0; r < p.nroots; r++) {
    int root = p.roots[r];
    memset(reach, 0, (size_t)p.nv + 1);
    for (int v = 0; v < p.nv; v++) pe[v] = -1;
    qh = qt = 0; q[qt++] = root; reach[root] = 1;
    while (qh < qt) {
      int v = q[qh++];
      for (int k = off[v]; k < off[v + 1]; k++) if (!reach[adj[k]]) { reach[adj[k]] = 1; pe[adj[k]] = eid[k]; q[qt++] = adj[k]; }
    }
    char lab[512];
    pk_label(&p, root, lab, sizeof lab);
    /* blockers: an opaque site in a function the root reaches that may run a park */
    int nblk = 0;
    for (int i = 0; i < p.nop; i++) {
      PkOpaque *o = &p.op[i];
      if (!reach[o->owner]) continue;
      int parks = 0;
      if (o->kind == OP_ANY) parks = any_mp;
      else if (o->kind == OP_NAMES) { int cnt; pk_names_of(&p, p.names[o->arg].name, &cnt); for (int j = 0; j < cnt; j++) parks |= mp[p.names[o->arg + j].scope]; }
      else if (o->kind == OP_BLOCK) parks = mp[o->arg];
      else if (o->kind == OP_PROCS) parks = mp[p.procs];
      if (parks) nblk++;
    }
    if (!mp[root] && !nblk) { fprintf(out, "\nroot %s: never parks (no park point reachable)\n", lab); continue; }
    /* what it would transform */
    int ntr = 0, nsites = 0;
    long tr_nodes = 0;
    int *sites_of = sp_xcalloc((size_t)p.procs + 1, sizeof(int));
    for (int e = 0; e < p.ne; e++) {
      int a = p.ef[e], b = p.et[e];
      if (a < p.procs && reach[a] && mp[a] && mp[b] && p.es[e] >= 0) sites_of[a]++;
    }
    for (int v = 0; v < p.procs; v++) {
      if (!reach[v] || !mp[v] || !pk_is_fn_node(&p, v)) continue;
      ntr++; nsites += sites_of[v] + (p.seed[v] ? 1 : 0); tr_nodes += nodes_of[v];
    }
    /* the same without the wide edges: what typing the boxed receivers would leave */
    {
      unsigned char *mp2 = sp_xcalloc((size_t)p.nv + 1, 1), *re2 = sp_xcalloc((size_t)p.nv + 1, 1);
      int h = 0, t = 0;
      for (int v = 0; v < p.nv; v++) if (p.seed[v]) { mp2[v] = 1; q[t++] = v; }
      while (h < t) { int v = q[h++]; for (int k = roff[v]; k < roff[v + 1]; k++) if (!p.ew[reid[k]] && !mp2[radj[k]]) { mp2[radj[k]] = 1; q[t++] = radj[k]; } }
      h = t = 0; q[t++] = root; re2[root] = 1;
      while (h < t) { int v = q[h++]; for (int k = off[v]; k < off[v + 1]; k++) if (!p.ew[eid[k]] && !re2[adj[k]]) { re2[adj[k]] = 1; q[t++] = adj[k]; } }
      int n2 = 0, s2 = 0; long nd2 = 0;
      int *so2 = sp_xcalloc((size_t)p.procs + 1, sizeof(int));
      for (int e = 0; e < p.ne; e++) { int a = p.ef[e], b = p.et[e]; if (!p.ew[e] && a < p.procs && re2[a] && mp2[a] && mp2[b] && p.es[e] >= 0) so2[a]++; }
      for (int v = 0; v < p.procs; v++) if (re2[v] && mp2[v] && pk_is_fn_node(&p, v)) { n2++; s2 += so2[v] + (p.seed[v] ? 1 : 0); nd2 += nodes_of[v]; }
      /* the wide call sites that pull the most into the closure: by the functions a wide edge alone makes may-park */
      (void)n2; (void)s2; (void)nd2;
      int nwide = 0;
      for (int e = 0; e < p.ne; e++) if (p.ew[e] && p.ef[e] < p.procs && reach[p.ef[e]] && mp[p.et[e]] && !mp2[p.et[e]] && p.es[e] >= 0) nwide++;
      fprintf(out, "\nroot %s: %d edges into the closure come from the arms of boxed dispatches, at sites such as:\n", lab, nwide);
      /* the call sites with the most of them (a type there narrows the dispatch) */
      int top[12], tc[12], nt2 = 0;
      for (int e = 0; e < p.ne; e++) {
        if (!(p.ew[e] && p.ef[e] < p.procs && reach[p.ef[e]] && mp[p.et[e]] && !mp2[p.et[e]] && p.es[e] >= 0)) continue;
        int site = p.es[e], seen2 = 0;
        for (int j = 0; j < nt2; j++) if (top[j] == site) { tc[j]++; seen2 = 1; }
        if (!seen2) { if (nt2 < 12) { top[nt2] = site; tc[nt2] = 1; nt2++; } }
      }
      for (int i = 0; i < nt2; i++) {
        char at[256], ow[512];
        pk_site(&p, top[i], at, sizeof at);
        pk_label(&p, own[top[i]] >= 0 ? own[top[i]] : 0, ow, sizeof ow);
        fprintf(out, "    %s  .%s (%d methods) in %s\n", at, nt_str(p.nt, top[i], "name") ? nt_str(p.nt, top[i], "name") : "?", tc[i], ow);
      }
      free(mp2); free(re2); free(so2);
    }
    fprintf(out, "\nroot %s: %s\n", lab, nblk ? "STACKFUL (blockers below)" : "stackless");
    fprintf(out, "  transforms %d of %d functions (%.1f%%), %d park-capable call sites; their code: %.1f%% of the program's nodes\n",
            ntr, nfn, nfn ? 100.0 * ntr / nfn : 0.0, nsites, nodes_all ? 100.0 * (double)tr_nodes / (double)nodes_all : 0.0);
    if (nblk) {
      fprintf(out, "  blockers (%d):\n", nblk);
      int shown = 0;
      for (int i = 0; i < p.nop && shown < 20; i++) {
        PkOpaque *o = &p.op[i];
        if (!reach[o->owner]) continue;
        int parks = 0;
        if (o->kind == OP_ANY) parks = any_mp;
        else if (o->kind == OP_NAMES) { int cnt; pk_names_of(&p, p.names[o->arg].name, &cnt); for (int j = 0; j < cnt; j++) parks |= mp[p.names[o->arg + j].scope]; }
        else if (o->kind == OP_BLOCK) parks = mp[o->arg];
        else if (o->kind == OP_PROCS) parks = mp[p.procs];
        if (!parks) continue;
        char at[256], ow[512];
        pk_site(&p, o->site, at, sizeof at);
        pk_label(&p, o->owner, ow, sizeof ow);
        fprintf(out, "    %s: %s, in %s\n", at, o->why, ow);
        pk_print_path(&p, pe, o->owner, out);
        shown++;
      }
    }
    /* the transformed functions with the most sites */
    int top[15], ntop = 0;
    for (int v = 0; v < p.procs; v++) {
      if (!reach[v] || !mp[v] || !pk_is_fn_node(&p, v)) continue;
      int s = sites_of[v] + (p.seed[v] ? 1 : 0), at = ntop;
      while (at > 0 && (sites_of[top[at - 1]] + (p.seed[top[at - 1]] ? 1 : 0)) < s) at--;
      if (at >= 15) continue;
      if (ntop < 15) ntop++;
      for (int j = ntop - 1; j > at; j--) top[j] = top[j - 1];
      top[at] = v;
    }
    fprintf(out, "  transformed functions, most sites first:\n");
    for (int i = 0; i < ntop; i++) {
      char l2[512];
      pk_label(&p, top[i], l2, sizeof l2);
      fprintf(out, "    %3d sites  %5ld nodes  %s\n", sites_of[top[i]] + (p.seed[top[i]] ? 1 : 0), nodes_of[top[i]], l2);
    }
    if (getenv("SPINEL_PARK_REPORT_ALL")) {
      fprintf(out, "  escaped procs that may park (reached from any untracked proc call):\n");
      for (int b = 0; b < p.nb; b++)
        if (p.pool[b] && mp[p.ns + b]) { char l2[512]; pk_label(&p, p.ns + b, l2, sizeof l2); fprintf(out, "    %s\n", l2); }
      fprintf(out, "  all transformed functions:\n");
      for (int v = 0; v < p.procs; v++) {
        if (!reach[v] || !mp[v] || !pk_is_fn_node(&p, v)) continue;
        char l2[512];
        pk_label(&p, v, l2, sizeof l2);
        fprintf(out, "    %3d sites  %5ld nodes  %s\n", sites_of[v] + (p.seed[v] ? 1 : 0), nodes_of[v], l2);
      }
    }
    /* SPINEL_PARK_WHY=text: for each transformed function whose name holds it, a path down to a park point */
    const char *why = getenv("SPINEL_PARK_WHY");
    if (why) {
      int *wq = sp_xmalloc(sizeof(int) * ((size_t)p.nv + 1)), *wpe = sp_xmalloc(sizeof(int) * ((size_t)p.nv + 1));
      for (int v0 = 0; v0 < p.procs; v0++) {
        if (!reach[v0] || !mp[v0]) continue;
        char l2[512];
        pk_label(&p, v0, l2, sizeof l2);
        if (!strstr(l2, why)) continue;
        for (int v = 0; v < p.nv; v++) wpe[v] = -2;
        int h = 0, t = 0, found = -1;
        wq[t++] = v0; wpe[v0] = -1;
        while (h < t && found < 0) {
          int v = wq[h++];
          if (p.seed[v]) { found = v; break; }
          for (int k = off[v]; k < off[v + 1]; k++) { int w = adj[k]; if (mp[w] && wpe[w] == -2) { wpe[w] = eid[k]; wq[t++] = w; } }
        }
        fprintf(out, "  why %s parks:\n", l2);
        if (found >= 0) pk_print_path(&p, wpe, found, out);
      }
      free(wq); free(wpe);
    }
    free(sites_of);
  }
  free(reach); free(pe); free(q); free(mp); free(own); free(nodes_of);
  free(roff); free(radj); free(reid); free(off); free(adj); free(eid);
  free(p.blk_of); free(p.blk_node); free(p.blk_call); free(p.blk_kind); free(p.names);
  free(p.tbuf); free(p.ew); free(p.ef); free(p.et); free(p.es); free(p.seed); free(p.seed_site); free(p.op); free(p.roots);
}
