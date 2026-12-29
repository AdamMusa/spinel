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

#include "ast_build.h"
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
  const int *par_unused;   /* (the parent map is read fresh, PK_PAR: a node's edit retires it, and the next read frees it) */
  int *rpar;   /* (the plan's: each node's parent in the tree the program reaches, an orphan's holder never) */
  int ns, nb, procs, hub_base, nnames, nv;
  int *blk_of;              /* [nn] BlockNode/LambdaNode id -> lifted block index, else -1 */
  int *blk_node, *blk_call; /* [nb] */
  unsigned char *blk_kind;  /* [nb] PK_* */
  PkName *names;            /* method scopes by name, sorted */
  int *ef, *et, *es, ne, cap;   /* edges: from, to, the call node that makes it */
  unsigned char *ew;        /* the edge comes from a boxed dispatch its class facts do not bound */
  unsigned char *ebk;       /* the edge runs a proc the function's own &block holds: it makes the function
                               transformable when that proc parks, but not its callers (they have their own edge to
                               the block they hand it) */
  int cur_bk;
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
  int *stamp, stamp_cap, stamp_gen;   /* per call node, for counting sites once */
  int *pf_src;               /* [ns] the source scope a proc-form clone is emitted from, else -1 */
  int *poly_call, npoly_call, cpoly_call;   /* boxed .call sites (P2: inline Proc arm)
  */
  long narrowed, wide;       /* calls whose targets were narrowed by class facts, and left at every method of the name */
} PK;
#define PK_PAR(p) (comp_parent_map((p)->c))

static void pk_edge(PK *p, int from, int to, int site) {
  if (p->ne == p->cap) {
    p->cap = p->cap ? p->cap * 2 : 1024;
    p->ef = sp_xrealloc(p->ef, sizeof(int) * (size_t)p->cap);
    p->et = sp_xrealloc(p->et, sizeof(int) * (size_t)p->cap);
    p->es = sp_xrealloc(p->es, sizeof(int) * (size_t)p->cap);
    p->ew = sp_xrealloc(p->ew, (size_t)p->cap);
    p->ebk = sp_xrealloc(p->ebk, (size_t)p->cap);
  }
  p->ef[p->ne] = from; p->et[p->ne] = to; p->es[p->ne] = site; p->ew[p->ne] = (unsigned char)p->cur_wide; p->ebk[p->ne] = (unsigned char)p->cur_bk; p->ne++;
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
static int pk_targets(PK *p, int n);
static int pk_scope_is_fn(Compiler *c, int s);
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
  if (!a_block_is_lifted(c, call)) {
    /* (codegen also lifts a literal block for a target it keeps as a function of its own that takes &blk, or a
       proc-form clone a boxed dispatch reaches) */
    int nt2 = pk_targets(p, call);
    for (int i = 0; i < nt2; i++) {
      const Scope *m = &c->scopes[p->tbuf[i]];
      if (m->is_proc_form || (m->blk_param && m->blk_param[0] && pk_scope_is_fn(c, p->tbuf[i]))) return PK_PROC;
    }
    return PK_NONE;
  }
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
  for (int q = PK_PAR(p)[n], d = 0; q >= 0 && d < 10000; q = PK_PAR(p)[q], d++) {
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
  if (v < p->ns) {
    /* (a proc-form clone is emitted when its source is reached: Scope.reachable is the source's) */
    int live = p->c->scopes[v].reachable || (p->pf_src && p->pf_src[v] >= 0 && p->c->scopes[p->pf_src[v]].reachable);
    return live && pk_scope_is_fn(p->c, v);
  }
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


static int pk_container_read(const char *nm) {
  static const char *const names[] = { "[]", "fetch", "first", "last", "dig", "sample", "pop", "shift", "min", "max",
                                        "find", "detect", "at", "values_at", "slice", NULL };
  if (!nm) return 0;
  for (int i = 0; names[i]; i++) if (sp_streq(nm, names[i])) return 1;
  return 0;
}
static int pk_container_write(const char *nm) {
  static const char *const names[] = { "<<", "push", "append", "unshift", "prepend", "insert", "[]=", "store", "add",
                                        "concat", "replace", NULL };
  if (!nm) return 0;
  for (int i = 0; names[i]; i++) if (sp_streq(nm, names[i])) return 1;
  return 0;
}
static int pk_container_iter(const char *nm) {
  static const char *const names[] = { "each", "each_value", "each_pair", "each_with_index", "map", "select", "filter",
                                        "reject", "find", "detect", "any?", "all?", "none?", "each_with_object", "filter_map",
                                        "flat_map", "reverse_each", "sort_by", "min_by", "max_by", "sum", "count", "group_by",
                                        "partition", "inject", "reduce", "collect", "each_entry", NULL };
  if (!nm) return 0;
  for (int i = 0; names[i]; i++) if (sp_streq(nm, names[i])) return 1;
  return 0;
}
static PkSrc pk_src(PK *p, int n);


static void pk_flow(PK *p, int v, PkSrc s);
/* An instance variable's bucket: by its class's hierarchy (the root class below Object), so @blk of two unrelated
   classes are apart; a module's or Object's code reads 'R' (every bucket of the name flows there) and writes 'W'
   (which flows into every bucket of the name) */
static int pk_ivar_var(PK *p, int node, const char *name, int write) {
  Compiler *c = p->c;
  int s = c->nscope[node];
  int k = s >= 0 && s < p->ns ? c->scopes[s].class_id : -1;
  int cm = s >= 0 && s < p->ns && c->scopes[s].is_cmethod;
  if (k < 0 || k >= c->nclasses || k == c->toplevel_class || comp_class_is_module(c, &c->classes[k]))
    return pk_var(p, write ? 'W' : 'R', 0, name);
  int obj = comp_core_class(c, CORE_OBJECT);
  for (int steps = 0; steps < c->nclasses; steps++) {
    int up = c->classes[k].parent;
    if (up < 0 || up == obj || up >= c->nclasses) break;
    k = up;
  }
  return pk_var(p, cm ? 'J' : 'I', k, name);
}
/* the module buckets of each name, linked to the class buckets (pk_ivar_var) */
static void pk_ivar_links(PK *p) {
  for (int v = 0; v < p->nvar; v++) {
    char kd = p->vkey[v][0];
    if (kd != 'I' && kd != 'J') continue;
    const char *nm = strchr(p->vkey[v], ':');
    if (!nm) continue;
    nm++;
    PkSrc w = { SRC_VAR, pk_var(p, 'W', 0, nm) };
    pk_flow(p, v, w);
    PkSrc self = { SRC_VAR, v };
    pk_flow(p, pk_var(p, 'R', 0, nm), self);
  }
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
  if (k == NK_InstanceVariableReadNode) { r.kind = SRC_VAR; r.v = pk_ivar_var(p, n, nt_str(nt, n, "name"), 0); return r; }
  if (k == NK_GlobalVariableReadNode) { r.kind = SRC_VAR; r.v = pk_var(p, 'G', 0, nt_str(nt, n, "name")); return r; }
  if (k == NK_ClassVariableReadNode) { r.kind = SRC_VAR; r.v = pk_var(p, 'C', 0, nt_str(nt, n, "name")); return r; }
  if (k == NK_ConstantReadNode || k == NK_ConstantPathNode) {
    const char *cn = nt_str(nt, n, "name");
    if (cn) { r.kind = SRC_VAR; r.v = pk_var(p, 'K', 0, cn); return r; }
  }
  /* an element read from a tracked container: v[i], v.fetch(k), v.first, ... */
  if (k == NK_CallNode && pk_container_read(nt_str(nt, n, "name"))) {
    PkSrc cs = pk_src(p, nt_ref(nt, n, "receiver"));
    if (cs.kind == SRC_VAR) { r.kind = SRC_VAR; r.v = pk_var(p, 'E', cs.v, ""); return r; }
  }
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
  if (k == NK_CallNode ||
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
static int pk_targets_raw(PK *p, int n);
/* A dispatch over several yielding methods (spliced where one is called alone) calls their proc-form clones, with
   the block lifted (emit_inline_call_x): those clones are the targets. */
static int pk_targets(PK *p, int n) {
  int cnt = pk_targets_raw(p, n);

  if ((cnt > 1 || nt_int(p->nt, n, "park_pf", 0)) && nt_kind(p->nt, n) == NK_CallNode && nt_ref(p->nt, n, "block") >= 0)
    for (int i = 0; i < cnt; i++) {
      const Scope *m = &p->c->scopes[p->tbuf[i]];
      int pc = pk_scope_is_fn(p->c, p->tbuf[i]) ? -1 : comp_scope_pf_clone(p->c, m);
      if (pc >= 0 && pc < p->ns) p->tbuf[i] = pc;
    }
  return cnt;
}
static int pk_targets_raw(PK *p, int n) {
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
static int pk_followed(PK *p, int n);
static int pk_followed(PK *p, int n) {
  const NodeTable *nt = p->nt;
  int q = PK_PAR(p)[n];
  if (q < 0) return 0;
  NodeKind qk = nt_kind(nt, q);
  if (qk == NK_ParenthesesNode) return 1;   /* (its value is the parentheses', followed there) */
  if (qk == NK_LocalVariableWriteNode || qk == NK_InstanceVariableWriteNode ||
      qk == NK_LocalVariableOrWriteNode || qk == NK_InstanceVariableOrWriteNode ||
      qk == NK_GlobalVariableWriteNode || qk == NK_GlobalVariableOrWriteNode ||
      qk == NK_ClassVariableWriteNode || qk == NK_ClassVariableOrWriteNode ||
      qk == NK_ConstantWriteNode || qk == NK_ConstantOrWriteNode || qk == NK_ConstantPathWriteNode)
    return nt_ref(nt, q, "value") == n;
  /* an element of a literal container that is itself stored in a tracked place */
  if (qk == NK_ArrayNode || qk == NK_AssocNode || qk == NK_HashNode || qk == NK_KeywordHashNode) {
    int lit = q;
    while (lit >= 0 && (nt_kind(nt, lit) == NK_AssocNode || nt_kind(nt, lit) == NK_HashNode ||
                        nt_kind(nt, lit) == NK_ArrayNode || nt_kind(nt, lit) == NK_KeywordHashNode)) {
      if (nt_kind(nt, lit) == NK_AssocNode && nt_ref(nt, lit, "key") == n) return 1;   /* (a key) */
      int up = PK_PAR(p)[lit];
      if (up < 0) return 0;
      NodeKind uk = nt_kind(nt, up);
      if (uk == NK_ArrayNode || uk == NK_HashNode || uk == NK_AssocNode || uk == NK_KeywordHashNode) { lit = up; continue; }
      return pk_followed(p, lit);
    }
    return 0;
  }
  if (qk == NK_CallNode && nt_ref(nt, q, "receiver") == n) return 1;   /* a method of the proc's own: call, arity */
  if (qk == NK_ArgumentsNode || qk == NK_BlockArgumentNode) {
    int call = qk == NK_ArgumentsNode ? PK_PAR(p)[q] : PK_PAR(p)[q];
    if (call < 0 || nt_kind(nt, call) != NK_CallNode) return 0;
    /* stored into a tracked container */
    if (qk == NK_ArgumentsNode && pk_container_write(nt_str(nt, call, "name")) && pk_src(p, nt_ref(nt, call, "receiver")).kind == SRC_VAR)
      return 1;
    /* a block handed to a builtin that runs it there and then (each(&b), instance_eval(&b)): consumed, and
       checked as that call's own opaque edge; only builtins that keep it let it escape */
    if (qk == NK_BlockArgumentNode) {
      const char *cn = nt_str(nt, call, "name");
      int tg0[CPT_MAX];
      if (cn && pk_call_targets(p, call, tg0, CPT_MAX) == 0 &&
          !(sp_streq(cn, "define_method") || sp_streq(cn, "define_singleton_method") || sp_streq(cn, "new") ||
            sp_streq(cn, "at_exit") || sp_streq(cn, "trap") || sp_streq(cn, "proc") || sp_streq(cn, "lambda") ||
            sp_streq(cn, "define_finalizer") || sp_streq(cn, "to_enum") || sp_streq(cn, "enum_for")))
        return 1;
    }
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
  /* a truth test: `if blk || x`, `blk && x` as a condition */
  if (qk == NK_OrNode || qk == NK_AndNode) {
    int top = q;
    while (PK_PAR(p)[top] >= 0 && (nt_kind(nt, PK_PAR(p)[top]) == NK_OrNode || nt_kind(nt, PK_PAR(p)[top]) == NK_AndNode ||
                                nt_kind(nt, PK_PAR(p)[top]) == NK_ParenthesesNode))
      top = PK_PAR(p)[top];
    int up = PK_PAR(p)[top];
    if (up < 0) return 0;
    NodeKind uk = nt_kind(nt, up);
    if ((uk == NK_IfNode || uk == NK_UnlessNode || uk == NK_WhileNode || uk == NK_UntilNode) && nt_ref(nt, up, "predicate") == top) return 1;
    if (qk == NK_AndNode && nt_ref(nt, q, "left") == n) return 1;   /* (blk && ...: only tested) */
    return 0;
  }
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
        if (s.kind) pk_flow(p, pk_ivar_var(p, n, nt_str(nt, n, "name"), 1), s);
      }
      else if (k == NK_GlobalVariableWriteNode || k == NK_GlobalVariableOrWriteNode) {
        PkSrc s = pk_src(p, nt_ref(nt, n, "value"));
        if (s.kind) pk_flow(p, pk_var(p, 'G', 0, nt_str(nt, n, "name")), s);
      }
      else if (k == NK_ClassVariableWriteNode || k == NK_ClassVariableOrWriteNode) {
        PkSrc s = pk_src(p, nt_ref(nt, n, "value"));
        if (s.kind) pk_flow(p, pk_var(p, 'C', 0, nt_str(nt, n, "name")), s);
      }
      else if (k == NK_ConstantWriteNode || k == NK_ConstantOrWriteNode || k == NK_ConstantPathWriteNode) {
        PkSrc s = pk_src(p, nt_ref(nt, n, "value"));
        const char *cn = nt_str(nt, n, "name");
        if (!cn && k == NK_ConstantPathWriteNode) cn = nt_str(nt, nt_ref(nt, n, "target"), "name");
        if (s.kind && cn) pk_flow(p, pk_var(p, 'K', 0, cn), s);
      }
      /* a literal container stored in a tracked place: its elements are the place's elements */
      if (k == NK_ArrayNode || k == NK_HashNode || k == NK_KeywordHashNode) {
        int top = n;
        while (PK_PAR(p)[top] >= 0 && (nt_kind(nt, PK_PAR(p)[top]) == NK_ArrayNode || nt_kind(nt, PK_PAR(p)[top]) == NK_HashNode ||
                                    nt_kind(nt, PK_PAR(p)[top]) == NK_AssocNode || nt_kind(nt, PK_PAR(p)[top]) == NK_KeywordHashNode))
          top = PK_PAR(p)[top];
        int w = PK_PAR(p)[top], target = -1;
        if (w >= 0 && nt_ref(nt, w, "value") == top) {
          NodeKind wk = nt_kind(nt, w);
          const char *wn = nt_str(nt, w, "name");
          if (wk == NK_LocalVariableWriteNode || wk == NK_LocalVariableOrWriteNode) target = pk_var(p, 'L', c->nscope[w], wn);
          else if (wk == NK_InstanceVariableWriteNode || wk == NK_InstanceVariableOrWriteNode) target = pk_ivar_var(p, w, wn, 1);
          else if (wk == NK_GlobalVariableWriteNode || wk == NK_GlobalVariableOrWriteNode) target = pk_var(p, 'G', 0, wn);
          else if (wk == NK_ClassVariableWriteNode || wk == NK_ClassVariableOrWriteNode) target = pk_var(p, 'C', 0, wn);
          else if ((wk == NK_ConstantWriteNode || wk == NK_ConstantOrWriteNode) && wn) target = pk_var(p, 'K', 0, wn);
        }
        if (target >= 0) {
          int ev = pk_var(p, 'E', target, "");
          int ec = 0;
          const int *el = nt_arr(nt, n, k == NK_ArrayNode ? "elements" : "elements", &ec);
          for (int i = 0; i < ec; i++) {
            int e = el[i];
            if (nt_kind(nt, e) == NK_AssocNode) e = nt_ref(nt, e, "value");
            PkSrc s = pk_src(p, e);
            if (s.kind) pk_flow(p, ev, s);
          }
        }
      }
      else if (k == NK_CallNode) {
        const char *cnm = nt_str(nt, n, "name");
        PkSrc rs = pk_src(p, nt_ref(nt, n, "receiver"));
        if (rs.kind == SRC_VAR && pk_container_write(cnm)) {
          int a2 = nt_ref(nt, n, "arguments"), ac2 = 0;
          const int *av2 = a2 >= 0 ? nt_arr(nt, a2, "arguments", &ac2) : NULL;
          for (int i = 0; i < ac2; i++) { PkSrc s = pk_src(p, av2[i]); if (s.kind) pk_flow(p, pk_var(p, 'E', rs.v, ""), s); }
        }
        /* iterating a tracked container: the block's parameters are its elements */
        int ib = nt_ref(nt, n, "block");
        if (rs.kind == SRC_VAR && ib >= 0 && nt_kind(nt, ib) == NK_BlockNode && pk_container_iter(cnm)) {
          int ev = pk_var(p, 'E', rs.v, "");
          if (p->vn[ev] || p->vunk[ev]) {
            int bp = nt_ref(nt, ib, "parameters"), pp = bp >= 0 ? nt_ref(nt, bp, "parameters") : -1, rc2 = 0;
            const int *req = pp >= 0 ? nt_arr(nt, pp, "requireds", &rc2) : NULL;
            PkSrc es = { SRC_VAR, ev };
            for (int i = 0; i < rc2; i++) {
              const char *pn = nt_str(nt, req[i], "name");
              if (pn) pk_flow(p, pk_var(p, 'L', c->nscope[ib], pn), es);
            }
          }
        }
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
            if (s.kind) {
              pk_flow(p, pk_var(p, 'L', tg[t], m->blk_param), s);
              int src0 = p->pf_src ? p->pf_src[tg[t]] : -1;
              if (src0 >= 0 && c->scopes[src0].blk_param && c->scopes[src0].blk_param[0])
                pk_flow(p, pk_var(p, 'L', src0, c->scopes[src0].blk_param), s);
            }
          }
        }
      }
    esc:
      /* a proc that goes where the flow does not follow joins the pool */
      if (k == NK_LocalVariableReadNode || k == NK_InstanceVariableReadNode || k == NK_LambdaNode || k == NK_CallNode ||
          k == NK_GlobalVariableReadNode || k == NK_ClassVariableReadNode || k == NK_ConstantReadNode || k == NK_ConstantPathNode) {
        PkSrc s = pk_src(p, n);
        if ((s.kind == SRC_VAR && p->vn[s.v] > 0) || s.kind == SRC_BLOCK) if (!pk_followed(p, n)) {
          if (getenv("SPINEL_PARK_DEBUG") && round == 0) {
            int q2 = PK_PAR(p)[n];
            fprintf(stderr, "park-escape: line %d kind %d parent kind %d (%s)\n", (int)nt_int(nt, n, "node_line", 0), (int)k,
                    q2 >= 0 ? (int)nt_kind(nt, q2) : -1, nt_file_path(nt, (int)nt_int(nt, n, "node_file", 0)) ? nt_file_path(nt, (int)nt_int(nt, n, "node_file", 0)) : "?");
          }
          pk_escape(p, s);
        }
      }
    }
    pk_ivar_links(p);
    if (!p->pf_changed) break;
  }
  if (getenv("SPINEL_PARK_DEBUG"))
    for (int v = 0; v < p->nvar; v++) {
      if (!p->vn[v] && !p->vunk[v]) continue;
      fprintf(stderr, "park-flow: %s%s:", p->vkey[v], p->vunk[v] ? " (+unknown)" : "");
      for (int i = 0; i < p->vn[v]; i++) fprintf(stderr, " b%d@%d", p->vset[v][i], (int)nt_int(nt, p->blk_node[p->vset[v][i]], "node_line", 0));
      fprintf(stderr, "\n");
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


/* Is node n a read of its method's &block parameter? An empty, known flow set there means only blocks
   spliced at the call sites reach it: their code is already counted in those callers. */
static int pk_is_blk_param_read(PK *p, int n) {
  if (n < 0 || nt_kind(p->nt, n) != NK_LocalVariableReadNode) return 0;
  int s = p->c->nscope[n];
  if (s < 0 || s >= p->ns) return 0;
  const char *bp = p->c->scopes[s].blk_param, *nm = nt_str(p->nt, n, "name");
  /* (the method's own read: one in a proc of its body is that proc's run of the block, a call of its own) */
  return bp && bp[0] && nm && sp_streq(bp, nm) && pk_owner(p, n) == s;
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
  p->pf_src = sp_xmalloc(sizeof(int) * ((size_t)p->ns + 1));
  for (int s0 = 0; s0 < p->ns; s0++) p->pf_src[s0] = -1;
  for (int s0 = 0; s0 < p->ns; s0++) { int pc = comp_scope_pf_clone(c, &c->scopes[s0]); if (pc >= 0 && pc < p->ns && pc != s0 && p->pf_src[pc] < 0) p->pf_src[pc] = s0; }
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
      call = PK_PAR(p)[n];
      if (call < 0 || !(nt_kind(nt, call) == NK_CallNode || nt_is_super_kind(nt_kind(nt, call))) ||
          nt_ref(nt, call, "block") != n)
        continue;
      if (nt_kind(nt, call) != NK_CallNode) kind = a_block_is_lifted(c, call) ? PK_PROC : PK_NONE;
      else kind = pk_block_kind(p, call, n);
      if (getenv("SPINEL_PARK_DEBUG")) {
        int nt2 = nt_kind(nt, call) == NK_CallNode ? pk_targets(p, call) : -9;
        fprintf(stderr, "park-block: line %d call .%s kind %d lifted %d targets %d scope %d/%d", (int)nt_int(nt, n, "node_line", 0),
                nt_str(nt, call, "name") ? nt_str(nt, call, "name") : "?", kind, a_block_is_lifted(c, call), nt2, c->nscope[n], c->nscope[call]);
        for (int i = 0; i < nt2 && i < 4; i++) fprintf(stderr, " t%d(pf %d blk %s fn %d)", p->tbuf[i], c->scopes[p->tbuf[i]].is_proc_form,
                                                       c->scopes[p->tbuf[i]].blk_param ? c->scopes[p->tbuf[i]].blk_param : "-", pk_scope_is_fn(c, p->tbuf[i]));
        fprintf(stderr, "\n");
      }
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
    p->cur_wide = 0; p->cur_bk = 0;
    if (k == NK_YieldNode) {
      int s = c->nscope[n], from = pk_owner(p, n);
      if (from < 0 || s < 0 || s >= p->ns) continue;
      /* a yield in a lifted body (a Fiber.new body, a proc) of a method spliced into its callers: it runs the block
         each caller gives, which codegen lifts and calls through a cell */
      if (from >= p->ns && pk_scope_is_fn(c, s) == 0) {
        for (int b = 0; b < p->nb; b++) {
          if (p->blk_kind[b] != PK_PROC || p->blk_call[b] < 0 || nt_kind(nt, p->blk_call[b]) != NK_CallNode) continue;
          int nt2 = pk_targets(p, p->blk_call[b]);
          for (int i = 0; i < nt2; i++) if (p->tbuf[i] == s) { pk_edge(p, from, p->ns + b, n); break; }
        }
        continue;
      }
      if (c->scopes[s].is_lowered_yield || c->scopes[s].is_proc_form) {
        const char *bp = c->scopes[s].blk_param;
        int v = bp && bp[0] ? pk_var(p, 'L', s, bp) : -1;
        p->cur_bk = v >= 0;
        if (v >= 0) for (int i = 0; i < p->vn[v]; i++) pk_edge(p, from, p->ns + p->vset[v][i], n);
        if (v < 0 || p->vunk[v] || p->vn[v] == 0) pk_edge(p, from, p->procs, n);
        p->cur_bk = 0;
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
          if (p->vunk[ps.v] || (p->vn[ps.v] == 0 && !pk_is_blk_param_read(p, nt_ref(nt, blk, "expression")))) pk_opaque(p, n, from, OP_PROCS, 0, "instance_exec/eval of a proc");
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
        p->cur_bk = pk_is_blk_param_read(p, recv);
        if (ps.kind == SRC_BLOCK) pk_edge(p, from, p->ns + ps.v, n);
        else if (ps.kind == SRC_VAR) {
          for (int i = 0; i < p->vn[ps.v]; i++) pk_edge(p, from, p->ns + p->vset[ps.v][i], n);
          if (p->vunk[ps.v] || (p->vn[ps.v] == 0 && !pk_is_blk_param_read(p, recv))) pk_edge(p, from, p->procs, n);
        }
        else pk_edge(p, from, p->procs, n);
        p->cur_bk = 0;
        continue;
      }
      if (rt == TY_METHOD) { pk_opaque(p, n, from, OP_ANY, 0, "a Method object's call"); continue; }
      /* a boxed value's call: a proc it holds is run by the runtime today (sp_poly_callable_call_kw), which
         cannot unwind; P2 emits an inline Proc arm for such a call in a transformed function (as it does for a
         BoundMethod), so it is an edge to each proc it may run, counted for P2. User classes' #call methods are
         dispatched in the emitted code (edges below). */
      if (rt == TY_POLY || rt == TY_UNKNOWN) {
        PkSrc ps = pk_src(p, recv);
        p->cur_bk = pk_is_blk_param_read(p, recv);
        if (ps.kind == SRC_VAR) {
          for (int i = 0; i < p->vn[ps.v]; i++) pk_edge(p, from, p->ns + p->vset[ps.v][i], n);
          if (p->vunk[ps.v]) pk_edge(p, from, p->procs, n);
        }
        else if (ps.kind == SRC_BLOCK) pk_edge(p, from, p->ns + ps.v, n);
        /* (an untracked boxed value's [] or === is an index or a match far more often than a proc's call: only
           call and () reach the pool) */
        else if (sp_streq(nm, "call") || sp_streq(nm, "()")) pk_edge(p, from, p->procs, n);
        if (ps.kind != SRC_VAR && ps.kind != SRC_BLOCK && !sp_streq(nm, "call") && !sp_streq(nm, "()")) goto not_proc_call;
        if (ps.kind == SRC_VAR && !p->vn[ps.v] && !p->vunk[ps.v] && !sp_streq(nm, "call") && !sp_streq(nm, "()")) goto not_proc_call;
        if (p->npoly_call == p->cpoly_call) { p->cpoly_call = p->cpoly_call ? p->cpoly_call * 2 : 64; p->poly_call = sp_xrealloc(p->poly_call, sizeof(int) * (size_t)p->cpoly_call); }
        p->poly_call[p->npoly_call++] = n;
      }
    }
  not_proc_call:;
    p->cur_bk = 0;
    /* a block handed on by value (&blk): whatever takes it may call it */
    int nonlit = blk >= 0 && nt_kind(nt, blk) != NK_BlockNode;
    int tg[CPT_MAX], cnt = pk_call_targets(p, n, tg, CPT_MAX);
    if (nonlit) {
      PkSrc ps = pk_src(p, nt_ref(nt, blk, "expression"));
      p->cur_bk = pk_is_blk_param_read(p, nt_ref(nt, blk, "expression"));
      int spliced = 0;
      for (int i = 0; i < cnt; i++) spliced |= !pk_scope_is_fn(c, tg[i]);
      if (cnt == 0 || spliced || cnt < 0) {
        /* (run by runtime C, or at the spliced yield in this function) */
        if (ps.kind == SRC_VAR) {
          for (int i = 0; i < p->vn[ps.v]; i++) {
            if (cnt == 0) pk_opaque(p, n, from, OP_BLOCK, p->ns + p->vset[ps.v][i], "a proc handed to a runtime method");
            else pk_edge(p, from, p->ns + p->vset[ps.v][i], n);
          }
          if (p->vunk[ps.v] || (p->vn[ps.v] == 0 && !pk_is_blk_param_read(p, nt_ref(nt, blk, "expression")))) {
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
      else {
        /* handed to a program method that keeps it: this function's frame is under that proc's run, so an edge to
           each proc (the callee's own run of it is its ebk edge) */
        if (ps.kind == SRC_VAR) {
          for (int i = 0; i < p->vn[ps.v]; i++) pk_edge(p, from, p->ns + p->vset[ps.v][i], n);
          if (p->vunk[ps.v] || (p->vn[ps.v] == 0 && !pk_is_blk_param_read(p, nt_ref(nt, blk, "expression")))) pk_edge(p, from, p->procs, n);
        }
        else if (ps.kind == SRC_BLOCK) pk_edge(p, from, p->ns + ps.v, n);
        else pk_edge(p, from, p->procs, n);
      }
      p->cur_bk = 0;
    }
    /* a literal block handed to a program method that keeps it: an edge from here to the block (it runs under this
       call); the method's own run of it is its ebk edge, so a method that parks only through blocks does not make
       every caller park */
    if (getenv("SPINEL_PARK_DEBUG") && blk >= 0 && nt_kind(nt, blk) == NK_BlockNode && p->blk_of[blk] >= 0) {
      int ec = cplan_emitted_targets(c, n, p->tbuf, CPT_MAX), en = cplan_entries(c, n, p->tbuf, CPT_MAX);
      fprintf(stderr, "park-call: line %d .%s kind %d targets %d (emitted %d, entries %d):", (int)nt_int(nt, n, "node_line", 0), nm,
              p->blk_kind[p->blk_of[blk]], cnt, ec, en);
      for (int i = 0; i < cnt; i++) { char l2[300]; pk_scope_label(p, tg[i], l2, sizeof l2); fprintf(stderr, " %s%s", l2, c->scopes[tg[i]].is_proc_form ? "(pf)" : ""); }
      fprintf(stderr, "\n");
    }
    if (blk >= 0 && nt_kind(nt, blk) == NK_BlockNode && p->blk_of[blk] >= 0 && p->blk_kind[p->blk_of[blk]] == PK_PROC && cnt > 0)
      pk_edge(p, from, p->ns + p->blk_of[blk], n);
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
  /* a proc-form clone emitted from its source's nodes (it owns none of its own) makes the source's calls, and runs
     the procs its own &block holds where the source's body reads the block */
  {
    int *owns = sp_xcalloc((size_t)p->ns + 1, sizeof(int));
    for (int n = 0; n < nn; n++) { int sc0 = c->nscope[n]; if (sc0 >= 0 && sc0 < p->ns) owns[sc0]++; }
    int ne0 = p->ne;
    for (int src = 0; src < p->ns; src++) {
      int pc = comp_scope_pf_clone(c, &c->scopes[src]);
      if (pc < 0 || pc >= p->ns || pc == src || owns[pc]) continue;
      for (int e = 0; e < ne0; e++) {
        if (p->ef[e] != src) continue;
        int to = p->et[e];
        p->cur_wide = p->ew[e]; p->cur_bk = p->ebk[e];
        if (p->ebk[e]) {
          /* (the source's run of its &block: the clone runs the procs its own &block holds) */
          const char *bp = c->scopes[pc].blk_param;
          int v = bp && bp[0] ? pk_var(p, 'L', pc, bp) : -1;
          if (v >= 0 && p->vn[v] > 0 && !p->vunk[v]) { for (int i = 0; i < p->vn[v]; i++) pk_edge(p, pc, p->ns + p->vset[v][i], p->es[e]); continue; }
          /* (none known yet, or not all: any proc that escapes, the pool) */
          if (v >= 0) { pk_edge(p, pc, p->procs, p->es[e]); continue; }
        }
        pk_edge(p, pc, to, p->es[e]);
      }
      if (p->seed[src] && !p->seed[pc]) { p->seed[pc] = 1; p->seed_site[pc] = p->seed_site[src]; }
    }
    p->cur_wide = 0; p->cur_bk = 0;
    free(owns);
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


/* The closure of root without the edges `cut` marks: functions and park-capable sites it would transform */
/* --stackless-fibers' verbose report: the functions from the root to the refused one (on the closure's edges), and from
   it to a park point (on the edges whose targets park) */
static void pk_vname(PK *p, int v, char *buf, size_t cap) {
  int n = v < p->ns ? p->c->scopes[v].def_node : v < p->procs ? p->blk_node[v - p->ns] : -1;
  char at[200] = "?";
  if (n >= 0) pk_site(p, n, at, sizeof at);
  snprintf(buf, cap, "%s (%s)", v < p->ns && p->c->scopes[v].name ? p->c->scopes[v].name : v < p->procs ? "block" : "procs", at);
}
static void pk_vpath(PK *p, int from, int to, const unsigned char *cut, const int *off, const int *adj, const int *eid,
                          const unsigned char *mp, int need_mp) {
  int nv = p->nv + 1, *prev = sp_xmalloc(sizeof(int) * (size_t)nv), *q = sp_xmalloc(sizeof(int) * (size_t)nv), h = 0, t = 0;
  for (int i = 0; i < nv; i++) prev[i] = -2;
  prev[from] = -1; q[t++] = from;
  int hit = -1;
  while (h < t && hit < 0) {
    int v = q[h++];
    if ((to >= 0 && v == to) || (to < 0 && p->seed[v])) { hit = v; break; }
    for (int k = off[v]; k < off[v + 1]; k++) {
      int w = adj[k];
      if (cut[eid[k]] || prev[w] != -2 || (need_mp && !(mp[w] & 1))) continue;
      prev[w] = v; q[t++] = w;
    }
  }
  char nb[260];
  if (hit < 0) fprintf(stderr, "    (no path)\n");
  else {
    int chain[64], nc = 0;
    for (int v = hit; v >= 0 && nc < 64; v = prev[v]) chain[nc++] = v;
    for (int i = nc - 1; i >= 0; i--) { pk_vname(p, chain[i], nb, sizeof nb); fprintf(stderr, "    %s %s\n", i == nc - 1 ? "  " : "->", nb); }
  }
  free(prev); free(q);
}
static void pk_closure(PK *p, int root, const unsigned char *cut, const int *off, const int *adj, const int *eid,
                       const int *roff, const int *radj, const int *reid, unsigned char *mp, unsigned char *re, int *q,
                       int *nfn, int *nsites) {
  memset(mp, 0, (size_t)p->nv + 1); memset(re, 0, (size_t)p->nv + 1);
  int h = 0, t = 0;
  for (int v = 0; v < p->nv; v++) if (p->seed[v]) { mp[v] = 1; q[t++] = v; }
  while (h < t) { int v = q[h++]; for (int k = roff[v]; k < roff[v + 1]; k++) if (!cut[reid[k]] && !p->ebk[reid[k]] && !mp[radj[k]]) { mp[radj[k]] = 1; q[t++] = radj[k]; } }
  /* (bit 2: transformable only because a proc its own &block holds parks) */
  for (int e = 0; e < p->ne; e++) if (!cut[e] && p->ebk[e] && (mp[p->et[e]] & 1) && !(mp[p->ef[e]] & 1)) mp[p->ef[e]] |= 2;
  /* ...and a function whose call hands a block on to a method that may park (bit 1 or 2): that method's park, through
     the block, unwinds through this function's frame too -- where the block runs only inside a proc of the method's
     own (`wrap { blk.call }`), no own-&block edge says so. To a fixpoint: its callers that hand it a block likewise. */
  for (int round = 0, grew = 1; grew && round < 64; round++) {
    grew = 0;
    for (int e = 0; e < p->ne; e++) {
      if (cut[e] || p->ebk[e]) continue;
      int f = p->ef[e], g = p->et[e], n = p->es[e];
      if (f < 0 || f >= p->nv || g < 0 || g >= p->nv || mp[f] || !mp[g] || n < 0) continue;
      if (nt_kind(p->nt, n) != NK_CallNode || nt_ref(p->nt, n, "block") < 0) continue;
      mp[f] |= 2; grew = 1;
    }
  }
  h = t = 0; q[t++] = root; re[root] = 1;
  while (h < t) { int v = q[h++]; for (int k = off[v]; k < off[v + 1]; k++) if (!cut[eid[k]] && !re[adj[k]]) { re[adj[k]] = 1; q[t++] = adj[k]; } }
  int f = 0, sc = 0;
  for (int v = 0; v < p->procs; v++) if (re[v] && mp[v] && pk_is_fn_node(p, v)) { f++; if (p->seed[v]) sc++; }
  /* park-capable sites: call nodes, each once */
  if (p->stamp_cap < p->nt->count + 1) { p->stamp_cap = p->nt->count + 1; p->stamp = sp_xrealloc(p->stamp, sizeof(int) * (size_t)p->stamp_cap); memset(p->stamp, 0, sizeof(int) * (size_t)p->stamp_cap); }
  p->stamp_gen++;
  for (int e = 0; e < p->ne; e++) {
    int a = p->ef[e], st = p->es[e];
    if (cut[e] || st < 0 || a >= p->procs || !re[a] || !mp[a] || !(mp[p->et[e]] & 1) || p->stamp[st] == p->stamp_gen) continue;
    p->stamp[st] = p->stamp_gen; sc++;
  }
  *nfn = f; *nsites = sc;
}

/* What a person reads as the receiver of call n */
static void pk_recv_text(PK *p, int n, char *buf, size_t cap) {
  const NodeTable *nt = p->nt;
  int r = nt_ref(nt, n, "receiver");
  if (r < 0) { snprintf(buf, cap, "self"); return; }
  NodeKind k = nt_kind(nt, r);
  const char *nm = nt_str(nt, r, "name");
  if (k == NK_LocalVariableReadNode && nm) {
    /* (a renamed block parameter keeps its name after the last _) */
    const char *u = strrchr(nm, '_');
    snprintf(buf, cap, "%s", (nm[0] == 'B' && u && u[1]) ? u + 1 : nm);
  }
  else if ((k == NK_InstanceVariableReadNode || k == NK_GlobalVariableReadNode || k == NK_ConstantReadNode) && nm) snprintf(buf, cap, "%s", nm);
  else if (k == NK_CallNode && nm) {
    char inner[200];
    pk_recv_text(p, r, inner, sizeof inner);
    snprintf(buf, cap, "%s.%s", inner, nm);
  }
  else snprintf(buf, cap, "(expression)");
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
    p.ns = c->nscopes;
  pk_build(&p);
  FILE *out = stderr;
  int *roff, *radj, *reid, *off, *adj, *eid;
  pk_csr(&p, 1, &roff, &radj, &reid);
  pk_csr(&p, 0, &off, &adj, &eid);
  if (getenv("SPINEL_PARK_EDGES")) {
    const char *want = getenv("SPINEL_PARK_EDGES");
    for (int e = 0; e < p.ne; e++) {
      char a[300], b[300];
      if (p.ef[e] >= p.procs) continue;
      pk_label(&p, p.ef[e], a, sizeof a);
      if (!strstr(a, want)) continue;
      pk_label(&p, p.et[e], b, sizeof b);
      fprintf(stderr, "park-edge: [%d] %s -> [%d] %s%s%s\n", p.ef[e], a, p.et[e], b, p.ebk[e] ? " (own &block)" : "", p.ew[e] ? " (boxed arm)" : "");
    }
    for (int v = 0; v < p.ns; v++) { char a[300]; pk_label(&p, v, a, sizeof a); if (strstr(a, want)) fprintf(stderr, "park-scope: [%d] %s fn %d pf %d src %d\n", v, a, pk_is_fn_node(&p, v), c->scopes[v].is_proc_form, p.pf_src[v]); }
  }
  /* may park: every node from which a park point is reachable */
  unsigned char *mp = sp_xcalloc((size_t)p.nv + 1, 1);
  int *q = sp_xmalloc(sizeof(int) * ((size_t)p.nv + 1)), qh = 0, qt = 0, nseeds = 0;
  for (int v = 0; v < p.nv; v++) if (p.seed[v]) { mp[v] = 1; q[qt++] = v; nseeds++; }
  while (qh < qt) {
    int v = q[qh++];
    for (int k = roff[v]; k < roff[v + 1]; k++) if (!p.ebk[reid[k]] && !mp[radj[k]]) { mp[radj[k]] = 1; q[qt++] = radj[k]; }
  }
  /* (bit 2: transformable only because a proc its own &block holds parks) */
  for (int e = 0; e < p.ne; e++) if (p.ebk[e] && (mp[p.et[e]] & 1) && !(mp[p.ef[e]] & 1)) mp[p.ef[e]] |= 2;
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
      else if (o->kind == OP_NAMES) { int cnt; pk_names_of(&p, p.names[o->arg].name, &cnt); for (int j = 0; j < cnt; j++) parks |= mp[p.names[o->arg + j].scope] & 1; }
      else if (o->kind == OP_BLOCK) parks = mp[o->arg] & 1;
      else if (o->kind == OP_PROCS) parks = mp[p.procs] & 1;
      if (parks) nblk++;
    }
    if (!mp[root] && !nblk) { fprintf(out, "\nroot %s: never parks (no park point reachable)\n", lab); continue; }
    /* what it would transform */
    int ntr = 0, nsites = 0;
    long tr_nodes = 0;
    int *sites_of = sp_xcalloc((size_t)p.procs + 1, sizeof(int));
    if (p.stamp_cap < p.nt->count + 1) { p.stamp_cap = p.nt->count + 1; p.stamp = sp_xrealloc(p.stamp, sizeof(int) * (size_t)p.stamp_cap); memset(p.stamp, 0, sizeof(int) * (size_t)p.stamp_cap); }
    p.stamp_gen++;
    for (int e = 0; e < p.ne; e++) {
      int a = p.ef[e], b = p.et[e], st = p.es[e];
      if (a < p.procs && reach[a] && mp[a] && (mp[b] & 1) && st >= 0 && p.stamp[st] != p.stamp_gen) { p.stamp[st] = p.stamp_gen; sites_of[a]++; }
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
      while (h < t) { int v = q[h++]; for (int k = roff[v]; k < roff[v + 1]; k++) if (!p.ew[reid[k]] && !p.ebk[reid[k]] && !mp2[radj[k]]) { mp2[radj[k]] = 1; q[t++] = radj[k]; } }
      h = t = 0; q[t++] = root; re2[root] = 1;
      while (h < t) { int v = q[h++]; for (int k = off[v]; k < off[v + 1]; k++) if (!p.ew[eid[k]] && !re2[adj[k]]) { re2[adj[k]] = 1; q[t++] = adj[k]; } }
      int n2 = 0, s2 = 0; long nd2 = 0;
      int *so2 = sp_xcalloc((size_t)p.procs + 1, sizeof(int));
      for (int e = 0; e < p.ne; e++) { int a = p.ef[e], b = p.et[e]; if (!p.ew[e] && a < p.procs && re2[a] && mp2[a] && mp2[b] && p.es[e] >= 0) so2[a]++; }
      for (int v = 0; v < p.procs; v++) if (re2[v] && mp2[v] && pk_is_fn_node(&p, v)) { n2++; s2 += so2[v] + (p.seed[v] ? 1 : 0); nd2 += nodes_of[v]; }
      /* the wide call sites that pull the most into the closure: by the functions a wide edge alone makes may-park */
      (void)n2; (void)s2; (void)nd2;
      int nwide = 0;
      for (int e = 0; e < p.ne; e++) if (p.ew[e] && p.ef[e] < p.procs && reach[p.ef[e]] && (mp[p.et[e]] & 1) && !mp2[p.et[e]] && p.es[e] >= 0) nwide++;
      fprintf(out, "\nroot %s: %d edges into the closure come from the arms of boxed dispatches, at sites such as:\n", lab, nwide);
      /* the call sites with the most of them (a type there narrows the dispatch) */
      int top[12], tc[12], nt2 = 0;
      for (int e = 0; e < p.ne; e++) {
        if (!(p.ew[e] && p.ef[e] < p.procs && reach[p.ef[e]] && (mp[p.et[e]] & 1) && !mp2[p.et[e]] && p.es[e] >= 0)) continue;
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
    { int npc = 0;
      for (int i = 0; i < p.npoly_call; i++) { int o = own[p.poly_call[i]]; if (o >= 0 && reach[o] && mp[o]) npc++; }
      if (npc) fprintf(out, "  needs P2's inline Proc arm at %d boxed .call sites in transformed functions (the runtime runs such a proc today)\n", npc); }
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
        else if (o->kind == OP_NAMES) { int cnt; pk_names_of(&p, p.names[o->arg].name, &cnt); for (int j = 0; j < cnt; j++) parks |= mp[p.names[o->arg + j].scope] & 1; }
        else if (o->kind == OP_BLOCK) parks = mp[o->arg] & 1;
        else if (o->kind == OP_PROCS) parks = mp[p.procs] & 1;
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

    /* SPINEL_PARK_RANK=n: the boxed dispatch sites whose arms that park pull the most into the closure, chosen
       greedily (each pick given the ones before it), with what typing them would leave */
    const char *rk = getenv("SPINEL_PARK_RANK");
    if (rk && mp[root]) {
      int want = atoi(rk) > 0 ? atoi(rk) : 30;
      unsigned char *cut = sp_xcalloc((size_t)p.ne + 1, 1), *mpx = sp_xmalloc((size_t)p.nv + 1), *rex = sp_xmalloc((size_t)p.nv + 1);
      int *qx = sp_xmalloc(sizeof(int) * ((size_t)p.nv + 1));
      /* candidates: the call sites of boxed-arm edges from transformed functions into may-park targets */
      int ncand = 0, ccap = 256, *cand = sp_xmalloc(sizeof(int) * (size_t)ccap);
      unsigned char *isc = sp_xcalloc((size_t)p.nt->count + 1, 1);
      for (int e = 0; e < p.ne; e++) {
        int a = p.ef[e], st = p.es[e];
        if (!p.ew[e] || st < 0 || a >= p.procs || !reach[a] || !mp[a] || !(mp[p.et[e]] & 1) || isc[st]) continue;
        isc[st] = 1;
        /* (a site whose every arm parks parks whatever its type: typing it removes nothing) */
        int quiet = 0;
        for (int e2 = 0; e2 < p.ne; e2++) if (p.es[e2] == st && p.ew[e2] && !(mp[p.et[e2]] & 1)) { quiet = 1; break; }
        if (!quiet) continue;
        if (ncand == ccap) { ccap *= 2; cand = sp_xrealloc(cand, sizeof(int) * (size_t)ccap); }
        cand[ncand++] = st;
      }
      /* each site's edges, by site */
      int f0, s0;
      pk_closure(&p, root, cut, off, adj, eid, roff, radj, reid, mpx, rex, qx, &f0, &s0);
      int *score = sp_xcalloc((size_t)ncand + 1, sizeof(int));
      for (int i = 0; i < ncand; i++) {
        for (int e = 0; e < p.ne; e++) if (p.es[e] == cand[i] && p.ew[e] && (mp[p.et[e]] & 1)) cut[e] = 1;
        int f1, s1;
        pk_closure(&p, root, cut, off, adj, eid, roff, radj, reid, mpx, rex, qx, &f1, &s1);
        score[i] = s0 - s1;
        for (int e = 0; e < p.ne; e++) if (p.es[e] == cand[i]) cut[e] = 0;
      }
      /* the top 120 by their own score go to the greedy round */
      int *ord = sp_xmalloc(sizeof(int) * ((size_t)ncand + 1));
      for (int i = 0; i < ncand; i++) ord[i] = i;
      for (int i = 0; i < ncand; i++) for (int j = i + 1; j < ncand; j++) if (score[ord[j]] > score[ord[i]]) { int t2 = ord[i]; ord[i] = ord[j]; ord[j] = t2; }
      int pool_n = ncand < 120 ? ncand : 120;
      unsigned char *taken = sp_xcalloc((size_t)pool_n + 1, 1);
      fprintf(out, "\n  boxed dispatch sites to type, by the park-capable sites each removes (greedy; %d candidates; closure now %d functions, %d sites):\n", ncand, f0, s0);
      int cf = f0, cs = s0;
      for (int pick = 0; pick < want && pick < pool_n; pick++) {
        int best = -1, bf = 0, bs = 0, gain = 0;
        for (int i = 0; i < pool_n; i++) {
          if (taken[i]) continue;
          int site = cand[ord[i]];
          for (int e = 0; e < p.ne; e++) if (p.es[e] == site && p.ew[e] && (mp[p.et[e]] & 1)) cut[e] |= 2;
          int f1, s1;
          pk_closure(&p, root, cut, off, adj, eid, roff, radj, reid, mpx, rex, qx, &f1, &s1);
          for (int e = 0; e < p.ne; e++) cut[e] &= (unsigned char)~2;
          /* (a cut that leaves a park point the root reaches now out of its closure severs a path the
             root really takes: whatever the type, that dispatch reaches a park) */
          int severs = 0;
          for (int v = 0; v < p.procs && !severs; v++) if (p.seed[v] && reach[v] && !(rex[v] && mpx[v])) severs = 1;
          if (severs) continue;
          if (cs - s1 > gain) { gain = cs - s1; best = i; bf = f1; bs = s1; }
        }
        if (best < 0) break;
        taken[best] = 1;
        int site = cand[ord[best]];
        for (int e = 0; e < p.ne; e++) if (p.es[e] == site && p.ew[e] && (mp[p.et[e]] & 1)) cut[e] = 1;
        char at[256], ow[512], rt2[256], arms[600];
        pk_site(&p, site, at, sizeof at);
        pk_label(&p, own[site] >= 0 ? own[site] : 0, ow, sizeof ow);
        pk_recv_text(&p, site, rt2, sizeof rt2);
        int na = 0, nall = 0; size_t al = 0; arms[0] = 0;
        for (int e = 0; e < p.ne; e++) {
          if (p.es[e] != site || !p.ew[e]) continue;
          nall++;
          if (!(mp[p.et[e]] & 1)) continue;
          if (na < 3) { char l2[300]; pk_label(&p, p.et[e], l2, sizeof l2); al += (size_t)snprintf(arms + al, sizeof arms - al, "%s%s", na ? ", " : "", l2); if (al >= sizeof arms) al = sizeof arms - 1; }
          na++;
        }
        fprintf(out, "    %2d. %s  %s.%s in %s\n        removes %d sites, %d functions (closure %d -> %d functions); %d of its %d arms park: %s%s\n",
                pick + 1, at, rt2, nt_str(p.nt, site, "name") ? nt_str(p.nt, site, "name") : "?", ow,
                cs - bs, cf - bf, cf, bf, na, nall, arms, na > 3 ? ", ..." : "");
        cf = bf; cs = bs;
      }
      fprintf(out, "  with all of those typed: %d functions, %d sites (from %d, %d)\n", cf, cs, f0, s0);
      free(cut); free(mpx); free(rex); free(qx); free(cand); free(isc); free(score); free(ord); free(taken);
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
  free(p.tbuf); free(p.pf_src); free(p.stamp); free(p.poly_call); free(p.ew); free(p.ebk); free(p.ef); free(p.et); free(p.es); free(p.seed); free(p.seed_site); free(p.op); free(p.roots);
}

/* ---- the plan --stackless-fibers acts on ------------------------------------
   For each Fiber.new body: its closure (the functions between it and the park points it reaches), checked against
   what the transform handles today. A body whose closure passes runs stackless; its functions are transformed, and
   each call in them that may park is a site, labelled at the statement that re-issues it on a rewind. Any other
   body stays a fiber with a stack. */
int g_stackless_fibers = 0;
/* --stackless-fibers applies to a program with a root of its own: a Fiber.new in its code (not the library's), or a
   method --park-root names. Any other program is compiled as without the flag, its library's fibers kept as they are. */
int park_program_has_roots(Compiler *c) {
  if (g_park_roots && *g_park_roots) return 1;
  const NodeTable *nt = c->nt;
  NT_FOREACH_KIND(nt, NK_CallNode, n) {
    const char *nm = nt_str(nt, n, "name");
    if (!nm || !sp_streq(nm, "new") || nt_int(nt, n, "node_bi", 0)) continue;
    const char *rc = pk_const_name(nt, nt_ref(nt, n, "receiver"));
    if (rc && sp_streq(rc, "Fiber")) return 1;
  }
  return 0;
}
static unsigned char *pl_fiber_ok;   /* [nn] Fiber.new call nodes that are stackless */
static unsigned char *pl_xform;      /* [ns] method scopes transformed */
static unsigned char *pl_xform_blk;  /* [nn] lifted block and lambda nodes whose proc bodies are transformed */
static int *pl_site;                 /* [nn] call node -> its site number in its function (1..), 0 */
static int *pl_label;                /* [nn] statement node -> the site number labelled before it, 0 */
static int pl_nn, pl_ns;
/* the rescue/ensure begins around a site, outermost first: a rewind enters each through its header, so its
   handler is armed again (codegen: _sp_rg<begin> before it, a dispatch at the start of its body) */
static int **pl_chain, *pl_nchain;
static int *pl_region_of_body;        /* [nn] the protected body (statements) of a begin around a site -> the begin + 1 */
static unsigned char *pl_is_region;   /* [nn] such a begin */

int park_fiber_stackless(Compiler *c, int call) { (void)c; return pl_fiber_ok && call >= 0 && call < pl_nn && pl_fiber_ok[call]; }
int park_scope_transformed(Compiler *c, int si) { (void)c; return pl_xform && si >= 0 && si < pl_ns && pl_xform[si]; }
int park_block_transformed(Compiler *c, int node) { (void)c; return pl_xform_blk && node >= 0 && node < pl_nn && pl_xform_blk[node]; }
int park_site_regions(Compiler *c, int site, const int **out) {
  (void)c;
  if (!pl_chain || site < 0 || site >= pl_nn || !pl_nchain[site]) { *out = NULL; return 0; }
  *out = pl_chain[site]; return pl_nchain[site];
}
int park_is_region(Compiler *c, int node) { (void)c; return pl_is_region && node >= 0 && node < pl_nn && pl_is_region[node]; }
int park_region_of_body(Compiler *c, int node) { (void)c; return pl_region_of_body && node >= 0 && node < pl_nn ? pl_region_of_body[node] - 1 : -1; }
/* the sites inside begin b: each one's number and where its rewind goes from b's body: the next begin inward, or -1
   for the site's own statement */
int park_region_dispatch(Compiler *c, int b, int *ks, int *nexts, int cap) {
  (void)c;
  int n = 0;
  for (int x = 0; x < pl_nn && n < cap; x++)
    for (int i = 0; pl_chain && i < pl_nchain[x]; i++)
      if (pl_chain[x][i] == b) { ks[n] = pl_site[x]; nexts[n] = i + 1 < pl_nchain[x] ? pl_chain[x][i + 1] : -1; n++; break; }
  return n;
}
int park_site_index(Compiler *c, int node) { (void)c; return pl_site && node >= 0 && node < pl_nn ? pl_site[node] : 0; }
int park_stmt_label(Compiler *c, int node) { (void)c; return pl_label && node >= 0 && node < pl_nn ? pl_label[node] : 0; }

/* A builtin's call with no effect a second run would repeat: a site's own receiver and arguments may hold these,
   since a rewind re-issues the call only to rebuild the callee's frame (the callee takes its own locals back and
   ignores what it is passed) */
static PK *pl_pk;
static int pl_pure(const NodeTable *nt, int n);
static int pl_pure_call(const NodeTable *nt, int n) {
  static const char *const ok[] = { "+", "-", "*", "/", "%", "**", "-@", "+@", "==", "!=", "<", ">", "<=", ">=", "<=>", "!",
    "&", "|", "^", "~", "to_s", "to_i", "to_f", "to_sym", "to_str", "inspect", "size", "length", "empty?", "nil?", "zero?",
    "positive?", "negative?", "[]", "first", "last", "dup", "frozen?", "abs", "floor", "ceil", "round", "succ", "pred",
    "key?", "include?", "start_with?", "end_with?", "bytesize", "count", "min", "max", "join", "freeze", NULL };
  const char *nm = nt_str(nt, n, "name");
  if (!nm || nt_ref(nt, n, "block") >= 0) return 0;
  int hit = 0;
  for (int i = 0; ok[i]; i++) if (sp_streq(nm, ok[i])) { hit = 1; break; }
  if (!hit || !pl_pk || pk_targets(pl_pk, n) != 0) return 0;   /* (a program method of the name: its effects are its own) */
  if (!pl_pure(nt, nt_ref(nt, n, "receiver"))) return 0;
  int args = nt_ref(nt, n, "arguments"), ac = 0;
  const int *av = args >= 0 ? nt_arr(nt, args, "arguments", &ac) : NULL;
  for (int i = 0; i < ac; i++) if (!pl_pure(nt, av[i])) return 0;
  return 1;
}
static int pl_pure(const NodeTable *nt, int n) {
  if (n < 0) return 1;
  switch (nt_kind(nt, n)) {
    case NK_CallNode: return pl_pure_call(nt, n);
    case NK_ParenthesesNode: { int bd = nt_ref(nt, n, "body"), bc = 0; const int *bs = bd >= 0 && nt_kind(nt, bd) == NK_StatementsNode ? nt_arr(nt, bd, "body", &bc) : NULL; return bc == 1 && pl_pure(nt, bs[0]); }
    case NK_InterpolatedStringNode: case NK_ArrayNode: {
      int pc = 0; const int *ps = nt_arr(nt, n, nt_kind(nt, n) == NK_ArrayNode ? "elements" : "parts", &pc);
      for (int i = 0; i < pc; i++) if (!pl_pure(nt, ps[i])) return 0;
      return 1;
    }
    case NK_KeywordHashNode: case NK_HashNode: {
      int ec = 0; const int *es = nt_arr(nt, n, "elements", &ec);
      for (int i = 0; i < ec; i++) {
        if (nt_kind(nt, es[i]) != NK_AssocNode) return 0;
        if (!pl_pure(nt, nt_ref(nt, es[i], "key")) || !pl_pure(nt, nt_ref(nt, es[i], "value"))) return 0;
      }
      return 1;
    }
    case NK_EmbeddedStatementsNode: { int st = nt_ref(nt, n, "statements"), bc = 0; const int *bs = st >= 0 ? nt_arr(nt, st, "body", &bc) : NULL; return bc <= 1 && (bc == 0 || pl_pure(nt, bs[0])); }
    case NK_LocalVariableReadNode: case NK_InstanceVariableReadNode: case NK_SelfNode: case NK_IntegerNode:
    case NK_FloatNode: case NK_StringNode: case NK_SymbolNode: case NK_NilNode: case NK_TrueNode: case NK_FalseNode:
    case NK_ConstantReadNode: case NK_ConstantPathNode:
      return 1;
    default: return 0;
  }
}
static int pl_has_kind_except(PK *p, int n, int site, int anc_only, const int *anc, int nanc) {
  /* (any call, yield or super in the subtree at n but the site and its ancestors) */
  const NodeTable *nt = p->nt;
  if (n < 0) return 0;
  NodeKind k = nt_kind(nt, n);
  if (n != site && (k == NK_CallNode || k == NK_YieldNode || nt_is_super_kind(k))) {
    int is_anc = 0;
    for (int i = 0; i < nanc; i++) if (anc[i] == n) is_anc = 1;
    if (!is_anc) return 1;
  }
  if (n == site) return 0;   /* (the site's own arguments are checked as pure) */
  if (k == NK_BlockNode || k == NK_LambdaNode || k == NK_DefNode) return 1;
  int ch;
  for (NtChildIter it = nt_children(nt, n); nt_child_next(nt, &it, &ch); ) if (pl_has_kind_except(p, ch, site, anc_only, anc, nanc)) return 1;
  return 0;
}
/* The statement a rewind re-issues site n from, or -1 where the transform cannot (a site in an expression with other
   effects ahead of it, in a block, under a rescue or an ensure); root: the function's body node */
static int pl_chain_tmp[32], pl_nchain_tmp;

/* the protected body of a region: a begin's statements, or the block body of a `loop do` call */
static int pl_region_body(const NodeTable *nt, int r) {
  if (nt_kind(nt, r) == NK_BeginNode) return nt_ref(nt, r, "statements");
  int b = nt_ref(nt, r, "block");
  return b >= 0 ? nt_ref(nt, b, "body") : -1;
}
static int pl_site_stmt(PK *p, int n, int root) {
  pl_nchain_tmp = 0;
  const NodeTable *nt = p->nt;
  {
    int bk = nt_ref(nt, n, "block");
    /* (a block literal is made again by a re-issue, with new cells: refused; `&x` of a plain read passes the same
       Proc again -- desugar_park_hoist makes a literal one so) */
    if (bk >= 0 && !(nt_kind(nt, bk) == NK_BlockArgumentNode && pl_pure(nt, nt_ref(nt, bk, "expression")) &&
                     nt_ref(nt, bk, "expression") >= 0) &&
        !(nt_kind(nt, bk) == NK_BlockNode && nt_int(nt, n, "park_pf", 0))) return -1;
    /* (nor one whose target the C splices into the caller: its yields are no sites of their own there; a park_pf call
       runs the clone instead, pk_targets) */
    if (bk >= 0) {
      int cnt = pk_targets(p, n);
      for (int t = 0; t < cnt; t++) if (p->tbuf[t] >= 0 && p->tbuf[t] < p->ns && !pk_scope_is_fn(p->c, p->tbuf[t])) return -1;
    }
  }
  /* (a receiver or an argument that is not a plain read is moved ahead of the statement into a temp by
     desugar_park_hoist, where the call can park: one left here the transform cannot re-issue) */
  if (!pl_pure(nt, nt_ref(nt, n, "receiver"))) return -1;
  int args = nt_ref(nt, n, "arguments"), ac = 0;
  const int *av = args >= 0 ? nt_arr(nt, args, "arguments", &ac) : NULL;
  for (int i = 0; i < ac; i++) if (!pl_pure(nt, av[i])) return -1;
  int anc[64], nanc = 0, stmt = -1, x = n, region = -1;
  for (int q = p->rpar[x]; q >= 0; x = q, q = p->rpar[q]) {
    NodeKind qk = nt_kind(nt, q);
    if (qk == NK_StatementsNode) { stmt = x; region = x; break; }
    if ((qk == NK_IfNode || qk == NK_UnlessNode || qk == NK_WhileNode || qk == NK_UntilNode) && nt_ref(nt, q, "predicate") == x) { stmt = q; region = x; break; }
    if (qk == NK_CallNode || qk == NK_ArgumentsNode || qk == NK_LocalVariableWriteNode || qk == NK_InstanceVariableWriteNode ||
        qk == NK_ParenthesesNode || qk == NK_ReturnNode) {
      if (qk == NK_CallNode && nanc < 64) anc[nanc++] = q;
      continue;
    }
    return -1;
  }
  if (stmt < 0) return -1;
  if (pl_has_kind_except(p, region, n, 1, anc, nanc)) return -1;
  /* the statement's own nesting, up to the body: plain control flow only */
  int rev[32], nrev = 0;
  for (int y = stmt, q = p->rpar[y]; q >= 0 && y != root; y = q, q = p->rpar[q]) {
    NodeKind qk = nt_kind(nt, q);
    if (q == root) break;
    if (qk == NK_StatementsNode || qk == NK_IfNode || qk == NK_UnlessNode || qk == NK_ElseNode || qk == NK_WhileNode || qk == NK_UntilNode) continue;
    if (qk == NK_BeginNode && nt_ref(nt, q, "statements") == y) {
      /* a site in the protected body of a begin, itself a statement (or the body) */
      int bq = p->rpar[q];
      int stmt_level = q == root || (bq >= 0 && (nt_kind(nt, bq) == NK_StatementsNode || nt_kind(nt, bq) == NK_DefNode));
      if (!stmt_level || nrev >= 32) return -1;
      if (nt_ref(nt, q, "rescue_clause") >= 0 || nt_ref(nt, q, "ensure_clause") >= 0) rev[nrev++] = q;
      if (q == root) break;
      continue;
    }
    if (qk == NK_DefNode || (qk == NK_BlockNode && q == root)) break;
    /* `loop do ... end`: a rescue StopIteration region around a plain loop, its block spliced (no loop state) */
    if (qk == NK_BlockNode && nt_ref(nt, q, "body") == y && p->blk_of[q] < 0) {
      int lc = p->rpar[q];
      const char *ln = lc >= 0 && nt_kind(nt, lc) == NK_CallNode ? nt_str(nt, lc, "name") : NULL;
      int lp = lc >= 0 ? p->rpar[lc] : -1;
      if (ln && sp_streq(ln, "loop") && nt_ref(nt, lc, "receiver") < 0 && nt_ref(nt, lc, "arguments") < 0 &&
          pk_targets(p, lc) == 0 && lp >= 0 && nt_kind(nt, lp) == NK_StatementsNode && nrev < 32) {
        rev[nrev++] = lc;
        y = lc; q = lp;   /* (on from the loop call, a statement) */
        if (q == root) break;
        continue;
      }
    }
    return -1;
  }
  for (int i = nrev - 1; i >= 0; i--) pl_chain_tmp[pl_nchain_tmp++] = rev[i];
  return stmt;
}

/* a proc-form clone the transform keeps a record of: one a call whose block may park runs (park_pf) */
static int pl_pf_ok(Compiler *c, int s) {
  if (!g_stackless_fibers) return 0;
  int src = -1;
  for (int i = 0; i < c->nscopes; i++) if (comp_scope_pf_clone(c, &c->scopes[i]) == s) { src = i; break; }
  if (src < 0 || !c->scopes[src].name) return 0;
  const NodeTable *nt = c->nt;
  NT_FOREACH_KIND(nt, NK_CallNode, id)
    if (nt_int(nt, id, "park_pf", 0) && sp_streq(nt_str(nt, id, "name"), c->scopes[src].name)) return 1;
  return 0;
}
void an_park_plan(Compiler *c) {
  if (!g_stackless_fibers) return;
  PK p;
  memset(&p, 0, sizeof p);
  p.c = c; p.nt = c->nt; p.ns = c->nscopes;
  /* (a tree parent map for the sites' statements: nt_parents answers the highest holder, which can be a node an
     edit left holding a child it no longer stands in the tree for -- a tail `return x` made x) */
  {
    int nnr = p.nt->count;
    p.rpar = sp_xmalloc(sizeof(int) * ((size_t)nnr + 1));
    for (int i = 0; i < nnr; i++) p.rpar[i] = -1;
    int *stk = sp_xmalloc(sizeof(int) * ((size_t)nnr + 1)), sp = 0;
    unsigned char *seen = sp_xcalloc((size_t)nnr + 1, 1);
    /* (from every file's program: a required file's tree is a program of its own) */
    NT_FOREACH_KIND(p.nt, NK_ProgramNode, root) {
      if (seen[root]) continue;
      seen[root] = 1; stk[sp++] = root;
      while (sp > 0) {
        int u = stk[--sp], ch;
        for (NtChildIter it = nt_children(p.nt, u); nt_child_next(p.nt, &it, &ch); )
          if (ch >= 0 && ch < nnr && !seen[ch]) { seen[ch] = 1; p.rpar[ch] = u; stk[sp++] = ch; }
      }
    }
    /* (a node no program reaches keeps the table's parent) */
    for (int i = 0; i < nnr; i++) if (!seen[i]) p.rpar[i] = PK_PAR(&p)[i];
    free(stk); free(seen);
  }
  pk_build(&p);
  pl_pk = &p;
  int nn = p.nt->count;
  free(pl_fiber_ok); free(pl_xform); free(pl_xform_blk); free(pl_site); free(pl_label);
  pl_nn = nn; pl_ns = p.ns;
  pl_fiber_ok = sp_xcalloc((size_t)nn + 1, 1);
  pl_xform = sp_xcalloc((size_t)p.ns + 1, 1);
  pl_xform_blk = sp_xcalloc((size_t)nn + 1, 1);
  pl_site = sp_xcalloc((size_t)nn + 1, sizeof(int));
  pl_label = sp_xcalloc((size_t)nn + 1, sizeof(int));
  int *roff, *radj, *reid, *off, *adj, *eid;
  pk_csr(&p, 1, &roff, &radj, &reid);
  pk_csr(&p, 0, &off, &adj, &eid);
  unsigned char *cut = sp_xcalloc((size_t)p.ne + 1, 1), *mp = sp_xmalloc((size_t)p.nv + 1), *re = sp_xmalloc((size_t)p.nv + 1);
  int *q = sp_xmalloc(sizeof(int) * ((size_t)p.nv + 1)), nf, nsites;
  int *own = sp_xmalloc(sizeof(int) * ((size_t)nn + 1));
  for (int n = 0; n < nn; n++) own[n] = c->nscope[n] >= 0 ? pk_owner(&p, n) : -1;
  unsigned char *cand = sp_xcalloc((size_t)p.procs + 1, 1);
  int *site_of = sp_xcalloc((size_t)nn + 1, sizeof(int));   /* call node -> its statement + 1, while a root is judged */
  if (pl_chain) { for (int i = 0; i < pl_nn; i++) free(pl_chain[i]); free(pl_chain); free(pl_nchain); }
  pl_chain = sp_xcalloc((size_t)nn + 1, sizeof(int *)); pl_nchain = sp_xcalloc((size_t)nn + 1, sizeof(int));
  free(pl_region_of_body); free(pl_is_region);
  pl_region_of_body = sp_xcalloc((size_t)nn + 1, sizeof(int)); pl_is_region = sp_xcalloc((size_t)nn + 1, 1);
  int **tchain = sp_xcalloc((size_t)nn + 1, sizeof(int *)); int *tn = sp_xcalloc((size_t)nn + 1, sizeof(int));
  const char *verbose = getenv("SPINEL_STACKLESS_VERBOSE");
  /* A stackless fiber has only the fields every fiber has (SP_FIBER_SLIM): a program that may transfer to, kill,
     raise into, or read the storage or backtrace of a fiber keeps every fiber's stack. */
  const char *off_why = NULL; int off_at = -1;
  NT_FOREACH_KIND(p.nt, NK_CallNode, n) {
    const char *nm = nt_str(p.nt, n, "name");
    int recv = nt_ref(p.nt, n, "receiver");
    if (!nm) continue;
    /* fiber-local state (Thread.current[:k], Fiber[:k]): a stackless fiber shares its stack owner's */
    if ((sp_streq(nm, "[]") || sp_streq(nm, "[]=") || sp_streq(nm, "key?") || sp_streq(nm, "fetch") || sp_streq(nm, "keys")) && recv >= 0) {
      const char *rc0 = pk_const_name(p.nt, recv);
      int tc = nt_kind(p.nt, recv) == NK_CallNode && sp_streq(nt_str(p.nt, recv, "name") ? nt_str(p.nt, recv, "name") : "", "current") &&
               pk_const_name(p.nt, nt_ref(p.nt, recv, "receiver")) && sp_streq(pk_const_name(p.nt, nt_ref(p.nt, recv, "receiver")), "Thread");
      if ((rc0 && sp_streq(rc0, "Fiber")) || tc) { off_why = "the program keeps fiber-local state (Thread.current[], Fiber[])"; off_at = n; break; }
    }
    if (recv < 0) continue;
    /* (names only a Fiber answers count on a boxed receiver too; names other classes have -- an Exception's
       backtrace, a Thread's -- only on a receiver typed a Fiber) */
    TyKind rt0 = infer_type(c, recv);
    int fib_only = sp_streq(nm, "transfer") || sp_streq(nm, "kill") || sp_streq(nm, "raise");
    int shared = sp_streq(nm, "backtrace") || sp_streq(nm, "backtrace_locations") || sp_streq(nm, "storage") ||
                 sp_streq(nm, "storage=") || sp_streq(nm, "blocking?");
    if ((fib_only && (rt0 == TY_FIBER || rt0 == TY_POLY || rt0 == TY_UNKNOWN)) || (shared && rt0 == TY_FIBER)) {
      off_why = "the program may transfer to, kill, raise into, or read the storage of a fiber"; off_at = n; break;
    }
  }
  for (int r = 0; r < p.nroots; r++) {
    int root = p.roots[r];
    if (root < p.ns) continue;   /* (only a Fiber.new body is a stackless root) */
    pk_closure(&p, root, cut, off, adj, eid, roff, radj, reid, mp, re, q, &nf, &nsites);
    const char *why = off_why; int why_at = off_at, why_v = -1;
    if (!why && !(mp[root])) why = "never parks";
    /* blockers: as the report judges them */
    for (int i = 0; i < p.nop && !why; i++) {
      PkOpaque *o = &p.op[i];
      if (!re[o->owner]) continue;
      int parks = 0;
      if (o->kind == OP_ANY) parks = 1;
      else if (o->kind == OP_NAMES) { int cnt; pk_names_of(&p, p.names[o->arg].name, &cnt); for (int j = 0; j < cnt; j++) parks |= mp[p.names[o->arg + j].scope] & 1; }
      else if (o->kind == OP_BLOCK) parks = mp[o->arg] & 1;
      else if (o->kind == OP_PROCS) parks = mp[p.procs] & 1;
      if (parks) { why = o->why; why_at = o->site; }
    }
    memset(cand, 0, (size_t)p.procs + 1);
    for (int v = 0; v < p.procs && !why; v++) {
      if (!re[v] || !mp[v] || !pk_is_fn_node(&p, v)) continue;
      if (v >= p.ns && v != root) {
        /* a proc body: a block a program method keeps, a proc or a lambda, run through sp_proc_call (which only
           forwards its call); not one with a lambda's return home */
        int bn0 = p.blk_node[v - p.ns];
        int lam_ret = 0;
        if (nt_kind(p.nt, bn0) == NK_LambdaNode)
          for (int m2 = bn0 + 1; m2 < nn && !lam_ret; m2++) {
            int x2 = m2; while (x2 >= 0 && x2 != bn0) x2 = PK_PAR(&p)[x2];
            if (x2 == bn0 && nt_kind(p.nt, m2) == NK_ReturnNode) lam_ret = 1;
          }
        if (p.blk_kind[v - p.ns] != PK_PROC || lam_ret) { why = "a block run another way, or a lambda with a return"; why_at = bn0; break; }
      }
      if (v < p.ns) {
        const Scope *m = &c->scopes[v];
        /* a run-time version entry picks the version the cells name when it is called: a rewind re-issues the call,
           and a redefinition made while the fiber was parked would send it to a version that kept no record (CRuby
           goes on in the old one) */
        if (m->entry != ENTRY_NONE) { why = "a method redefined at run time (a version entry)"; why_at = m->def_node; break; }
        const char *mw = m->env_host ? "a define_method body (an env)" : m->is_proc_form && !pl_pf_ok(c, v) ? "a proc form" :
                         m->is_lowered_yield ? "a lowered yield" : m->entry != ENTRY_NONE ? "a run-time version entry" :
                         m->is_ext_entry ? "an external entry" : NULL;
        if (mw) { static char wb[160]; snprintf(wb, sizeof wb, "a method the transform does not handle yet: %s", mw); why = wb; why_at = m->def_node; why_v = v; break; }
      }
      cand[v] = 1;
    }
    /* each site of each function: its statement */
    for (int n = 0; n < nn && !why; n++) {
      int o = own[n];
      if (o < 0 || o >= p.procs || !cand[o]) continue;
      if (nt_kind(p.nt, n) != NK_CallNode && nt_kind(p.nt, n) != NK_YieldNode) continue;
      int is_site = nt_kind(p.nt, n) == NK_CallNode && (pk_is_fiber_yield(p.nt, n) || pk_in_list(g_park_seeds, nt_str(p.nt, n, "name")));
      int hands_blk = nt_kind(p.nt, n) == NK_CallNode && nt_ref(p.nt, n, "block") >= 0;
      /* (a call that hands a block on to a method that may park through it, bit 2, is one as well: pk_mark_park) */
      for (int k = off[o]; k < off[o + 1] && !is_site; k++)
        if (p.es[eid[k]] == n && !cut[eid[k]] && ((mp[adj[k]] & 1) || (hands_blk && !p.ebk[eid[k]] && mp[adj[k]]))) is_site = 1;
      if (!is_site) continue;
      if (c->nscope[n] != (o < p.ns ? o : c->nscope[p.blk_node[o - p.ns]])) { why = "a site in code spliced from another method"; why_at = n; break; }
      int body = o < p.ns ? c->scopes[o].body : nt_ref(p.nt, p.blk_node[o - p.ns], "body");
      if (body >= 0 && o >= p.ns && nt_kind(p.nt, body) != NK_StatementsNode) { why = "a block whose body is not a statement list"; why_at = n; break; }
      int st = pl_site_stmt(&p, n, body);
      if (st < 0) { why = "a site the transform cannot re-issue (inside an expression with other calls, a block, or a rescue)"; why_at = n; break; }
      /* a call that hands its block on: the block's park unwinds through every method the call runs, which must keep a
         record too (where the park reaches it only through that block, the graph may not say so) */
      if (nt_kind(p.nt, n) == NK_CallNode && nt_ref(p.nt, n, "block") >= 0) {
        int cnt = pk_targets(&p, n), bad = 0;
        for (int t = 0; t < cnt && !bad; t++) if (p.tbuf[t] >= 0 && p.tbuf[t] < p.ns && !cand[p.tbuf[t]]) {
          bad = 1;
        }
        if (bad) { why = "a call that hands its block to a method the transform does not keep a record of"; why_at = n; break; }
      }
      if (site_of[st]) { why = "two sites in one statement"; why_at = n; break; }
      site_of[st] = n + 1;
      free(tchain[n]); tn[n] = pl_nchain_tmp; tchain[n] = NULL;
      if (pl_nchain_tmp) { tchain[n] = sp_xmalloc(sizeof(int) * (size_t)pl_nchain_tmp); memcpy(tchain[n], pl_chain_tmp, sizeof(int) * (size_t)pl_nchain_tmp); }
    }
    if (verbose) {
      char lab[512]; pk_label(&p, root, lab, sizeof lab);
      if (why) { char at[256] = "-"; if (why_at >= 0) pk_site(&p, why_at, at, sizeof at); fprintf(stderr, "stackless: %s stays stackful: %s (%s)\n", lab, why, at);
        if (why_v >= 0) {
          fprintf(stderr, "  reached by:\n"); pk_vpath(&p, root, why_v, cut, off, adj, eid, mp, 1);
          fprintf(stderr, "  parks through:\n"); pk_vpath(&p, why_v, -1, cut, off, adj, eid, mp, 1);
        } }
      else fprintf(stderr, "stackless: %s is stackless (%d functions, %d sites)\n", lab, nf, nsites);
    }
    if (!why) {
      pl_fiber_ok[p.blk_call[root - p.ns]] = 1;
      for (int v = 0; v < p.ns; v++) if (cand[v]) pl_xform[v] = 1;
      for (int v = p.ns; v < p.procs; v++) if (cand[v] && v != root) pl_xform_blk[p.blk_node[v - p.ns]] = 1;
      /* number the sites per function, and label their statements */
      for (int st = 0; st < nn; st++) {
        if (!site_of[st]) continue;
        int n = site_of[st] - 1, o = own[n];
        if (!pl_site[n]) {
          int k = 0;
          for (int m2 = 0; m2 < nn; m2++) if (pl_site[m2] && own[m2] == o && pl_site[m2] > k) k = pl_site[m2];
          pl_site[n] = k + 1;
        }
        pl_label[st] = pl_site[n];
        if (tn[n] && !pl_nchain[n]) {
          pl_chain[n] = tchain[n]; pl_nchain[n] = tn[n]; tchain[n] = NULL; tn[n] = 0;
          for (int i = 0; i < pl_nchain[n]; i++) {
            int bg = pl_chain[n][i], bs = pl_region_body(p.nt, bg);
            pl_is_region[bg] = 1;
            if (bs >= 0) pl_region_of_body[bs] = bg + 1;
          }
        }
      }
    }
    memset(site_of, 0, sizeof(int) * ((size_t)nn + 1));
  }
  for (int i = 0; i < nn; i++) free(tchain[i]);
  free(tchain); free(tn);
  free(cut); free(mp); free(re); free(q); free(own); free(cand); free(site_of); free(p.rpar);
  free(roff); free(radj); free(reid); free(off); free(adj); free(eid);
  free(p.blk_of); free(p.blk_node); free(p.blk_call); free(p.blk_kind); free(p.names);
  free(p.tbuf); free(p.pf_src); free(p.stamp); free(p.poly_call); free(p.ew); free(p.ebk);
  free(p.ef); free(p.et); free(p.es); free(p.seed); free(p.seed_site); free(p.op); free(p.roots);
  pl_pk = NULL;
}


/* ---- desugar_park_hoist (--stackless-fibers) ----------------------------------------------------------------
   A call that may park, with a receiver or an argument that is not a plain read, becomes `t = that; call(t)`: the
   transform re-issues a parked call on a rewind, so what it is passed must be read again, not computed again. Only
   where the order of evaluation stays Ruby's: a call that is a statement, or the value of an assignment or of a
   return, whose receiver and arguments run first anyway; and only for a call of a name that may reach a
   Fiber.yield, by names (a cheap bound taken before inference: the defs whose bodies call such a name). */
static int ph_reaches(const NodeTable *nt, int n, ANameHash *names, int depth) {
  if (n < 0 || depth > 400) return 0;
  NodeKind k = nt_kind(nt, n);
  if (k == NK_DefNode) return 0;
  if (k == NK_CallNode) {
    const char *nm = nt_str(nt, n, "name");
    if (nm && (anh_has(names, nm) || pk_is_fiber_yield(nt, n))) return 1;
  }
  if (k == NK_YieldNode && anh_has(names, "__yield__")) return 1;
  int ch;
  for (NtChildIter it = nt_children(nt, n); nt_child_next(nt, &it, &ch); ) if (ph_reaches(nt, ch, names, depth + 1)) return 1;
  return 0;
}
static int ph_plain(const NodeTable *nt, int n) {
  if (n < 0) return 1;
  switch (nt_kind(nt, n)) {
    case NK_LocalVariableReadNode: case NK_InstanceVariableReadNode: case NK_SelfNode: case NK_IntegerNode:
    case NK_FloatNode: case NK_StringNode: case NK_SymbolNode: case NK_NilNode: case NK_TrueNode: case NK_FalseNode:
    case NK_ConstantReadNode: case NK_ConstantPathNode:
      return 1;
    default: return 0;
  }
}
static int pi_call(Compiler *c, NodeTable *nt, int recv, const char *name, int arg, int like);
static ANameHash *ph_names_cur;
static ANameHash *ph_bi_defs;   /* (names the builtin library defines: a call of one with a block keeps its literal) */   /* (the names of desugar_park_hoist's run, for ph_branch_write) */
static int ph_stmts(Compiler *c, NodeTable *nt, ANameHash *names, int st, int blk);
/* a call's operands in the order Ruby evaluates them: its receiver, its arguments, a keyword hash's values (a plain
   key each); 0 where one cannot move (a splat, a block argument, forwarding, a double splat) */
typedef struct { int holder, kind, idx; } PhOp;   /* kind 0: holder's receiver; 1: ArgumentsNode holder's idx; 2: AssocNode holder's value; 3: ArrayNode holder's element idx; 4: StatementsNode holder's statement idx */
static int ph_ops(const NodeTable *nt, int call, PhOp *ops, int cap, int *nops) {
  int n = 0;
  if (nt_kind(nt, call) == NK_InterpolatedStringNode || nt_kind(nt, call) == NK_InterpolatedSymbolNode) {
    /* (an interpolation: its embedded expressions, in order; a literal part is no operand) */
    int pc = 0; const int *ps = nt_arr(nt, call, "parts", &pc);
    for (int e = 0; e < pc; e++) {
      NodeKind pk = nt_kind(nt, ps[e]);
      if (pk == NK_StringNode) continue;
      if (pk != NK_EmbeddedStatementsNode) return 0;
      int es = nt_ref(nt, ps[e], "statements"), ec = 0;
      if (es < 0) continue;
      nt_arr(nt, es, "body", &ec);
      if (ec != 1 || n >= cap) return 0;
      ops[n++] = (PhOp){ es, 4, 0 };
    }
    *nops = n;
    return 1;
  }
  if (nt_kind(nt, call) == NK_ArrayNode) {   /* (an Array literal: its elements, in order) */
    int ec = 0; const int *es = nt_arr(nt, call, "elements", &ec);
    for (int e = 0; e < ec; e++) {
      if (nt_kind(nt, es[e]) == NK_SplatNode || n >= cap) return 0;
      ops[n++] = (PhOp){ call, 3, e };
    }
    *nops = n;
    return 1;
  }
  if (nt_ref(nt, call, "receiver") >= 0 && n < cap) ops[n++] = (PhOp){ call, 0, 0 };
  int args = nt_ref(nt, call, "arguments"), ac = 0;
  const int *av = args >= 0 ? nt_arr(nt, args, "arguments", &ac) : NULL;
  for (int j = 0; j < ac; j++) {
    NodeKind ak = nt_kind(nt, av[j]);
    if (ak == NK_SplatNode || ak == NK_BlockArgumentNode || ak == NK_ForwardingArgumentsNode) return 0;
    if (ak == NK_KeywordHashNode) {
      int ec = 0; const int *es = nt_arr(nt, av[j], "elements", &ec);
      for (int e = 0; e < ec; e++) {
        if (nt_kind(nt, es[e]) != NK_AssocNode || !ph_plain(nt, nt_ref(nt, es[e], "key"))) return 0;
        if (n >= cap) return 0;
        ops[n++] = (PhOp){ es[e], 2, 0 };
      }
      continue;
    }
    if (n >= cap) return 0;
    ops[n++] = (PhOp){ args, 1, j };
  }
  *nops = n;
  return 1;
}
static int ph_get(const NodeTable *nt, PhOp o) {
  if (o.kind == 0) return nt_ref(nt, o.holder, "receiver");
  if (o.kind == 2) return nt_ref(nt, o.holder, "value");
  int ac = 0; const int *av = nt_arr(nt, o.holder, o.kind == 3 ? "elements" : o.kind == 4 ? "body" : "arguments", &ac);
  return o.idx < ac ? av[o.idx] : -1;
}
static void ph_set(NodeTable *nt, PhOp o, int v) {
  if (o.kind == 0) { nt_node_set_ref(nt, o.holder, "receiver", v); return; }
  if (o.kind == 2) { nt_node_set_ref(nt, o.holder, "value", v); return; }
  const char *key = o.kind == 3 ? "elements" : o.kind == 4 ? "body" : "arguments";
  int ac = 0; const int *av = nt_arr(nt, o.holder, key, &ac);
  int *na = sp_xmalloc(sizeof(int) * (size_t)(ac > 0 ? ac : 1));
  memcpy(na, av, sizeof(int) * (size_t)ac);
  na[o.idx] = v;
  nt_node_set_arr(nt, o.holder, key, na, ac);
  free(na);
}
/* `v = <if>` whose branches end in a value each (an else at every level): the write moved into each branch, its last
   statement's value written instead, so a branch's call that may park is a statement's (the if's value, and so the
   statement's, stays the written one). The write node itself goes to the first branch: no node is left holding the if. */
static int ph_branch_write(Compiler *c, NodeTable *nt, int w, int ifn, int first, int blk) {
  NodeKind k = nt_kind(nt, ifn);
  if (k != NK_IfNode && k != NK_UnlessNode) return 0;
  int th = nt_ref(nt, ifn, "statements");
  int el = nt_ref(nt, ifn, k == NK_IfNode ? "subsequent" : "else_clause");
  if (th < 0 || el < 0 || nt_kind(nt, th) != NK_StatementsNode) return 0;
  int tc = 0; nt_arr(nt, th, "body", &tc);
  if (tc <= 0) return 0;
  int es = -1;
  if (nt_kind(nt, el) == NK_ElseNode) {
    es = nt_ref(nt, el, "statements");
    int ec = 0;
    if (es < 0 || nt_kind(nt, es) != NK_StatementsNode || (nt_arr(nt, es, "body", &ec), ec <= 0)) return 0;
  }
  else if (nt_kind(nt, el) != NK_IfNode) return 0;
  /* (checked whole before any edit: an elsif chain's last level too) */
  if (es < 0) {
    for (int e = el; ; ) {
      if (nt_kind(nt, e) != NK_IfNode) return 0;
      int t2 = nt_ref(nt, e, "statements"), e2 = nt_ref(nt, e, "subsequent"), c2 = 0;
      if (t2 < 0 || nt_kind(nt, t2) != NK_StatementsNode || (nt_arr(nt, t2, "body", &c2), c2 <= 0) || e2 < 0) return 0;
      if (nt_kind(nt, e2) == NK_ElseNode) {
        int s2 = nt_ref(nt, e2, "statements"), c3 = 0;
        if (s2 < 0 || nt_kind(nt, s2) != NK_StatementsNode || (nt_arr(nt, s2, "body", &c3), c3 <= 0)) return 0;
        break;
      }
      e = e2;
    }
  }
  int lists[2] = { th, es };
  for (int b = 0; b < 2; b++) {
    int st = lists[b];
    if (st < 0) { if (!ph_branch_write(c, nt, w, el, 0, blk)) return 0; continue; }
    int bc = 0; const int *body = nt_arr(nt, st, "body", &bc);
    int last = body[bc - 1], nw = w;
    if (!(first && b == 0)) {
      int base = nt->count;
      nw = nt_new_node(nt, "LocalVariableWriteNode");
      if (nw < 0) return 0;
      comp_stamp_nodes_from(c, base, w);
      nt_node_set_str(nt, nw, "name", nt_str(nt, w, "name"));
      nt_node_set_int(nt, nw, "depth", nt_int(nt, w, "depth", 0));
      long long dc = nt_int(nt, w, "decl", -1);
      if (dc >= 0) nt_node_set_int(nt, nw, "decl", dc);
      nt_node_set_int(nt, nw, "node_line", nt_int(nt, last, "node_line", 0));
      nt_node_set_int(nt, nw, "node_file", nt_int(nt, last, "node_file", 0));
    }
    nt_node_set_ref(nt, nw, "value", last);
    int *nb = sp_xmalloc(sizeof(int) * (size_t)bc);
    memcpy(nb, nt_arr(nt, st, "body", &bc), sizeof(int) * (size_t)bc);
    nb[bc - 1] = nw;
    nt_node_set_arr(nt, st, "body", nb, bc);
    free(nb);
    for (int round = 0; ph_names_cur && round < 16; round++) if (!ph_stmts(c, nt, ph_names_cur, st, blk)) break;
  }
  return 1;
}
/* Does a rescue clause's body need the handler it runs in: a bare raise (the exception being handled), retry, redo,
   $! or $@, or a closure (which might do so later)? */
static int ph_needs_handler(const NodeTable *nt, int n, int depth) {
  if (n < 0 || depth > 400) return 0;
  NodeKind k = nt_kind(nt, n);
  if (k == NK_RetryNode || k == NK_RedoNode || k == NK_DefNode || k == NK_BlockNode || k == NK_LambdaNode) return 1;
  if (k == NK_GlobalVariableReadNode) {
    const char *g = nt_str(nt, n, "name");
    if (g && (sp_streq(g, "$!") || sp_streq(g, "$@"))) return 1;
  }
  if (k == NK_CallNode) {
    const char *cn = nt_str(nt, n, "name");
    if (cn && (sp_streq(cn, "raise") || sp_streq(cn, "fail")) && nt_ref(nt, n, "receiver") < 0 && nt_ref(nt, n, "arguments") < 0) return 1;
  }
  int ch;
  for (NtChildIter it = nt_children(nt, n); nt_child_next(nt, &it, &ch); ) if (ph_needs_handler(nt, ch, depth + 1)) return 1;
  return 0;
}
static int ph_new_lvar(Compiler *c, NodeTable *nt, const char *kind, const char *name, int like, int blk) {
  int base = nt->count, n = nt_new_node(nt, kind);
  if (n < 0) return -1;
  comp_stamp_nodes_from(c, base, like);
  nt_node_set_str(nt, n, "name", name);
  nt_node_set_int(nt, n, "node_line", nt_int(nt, like, "node_line", 0));
  nt_node_set_int(nt, n, "node_file", nt_int(nt, like, "node_file", 0));
  if (blk >= 0 && (nt_kind(nt, blk) == NK_BlockNode || nt_kind(nt, blk) == NK_LambdaNode)) nt_node_set_int(nt, n, "decl", blk);
  return n;
}
/* `begin B rescue E => e; C end` (a statement whose value goes unused, no ensure, no else) with C that may park:
   `m = nil; begin B rescue E => e; m = e end; if m; C; end` (m = true for a clause without a name). C then runs where a
   site can park, after the handler is gone, as it would once the clause ends; the clause must not need the handler
   (ph_needs_handler). Appends the statements to out; 0 where it does not apply. */
static int ph_rescue_out(Compiler *c, NodeTable *nt, ANameHash *names, int bg, int blk, int **out, int *nout, int *cout) {
  if (nt_ref(nt, bg, "ensure_clause") >= 0 || nt_ref(nt, bg, "else_clause") >= 0) return 0;
  int any = 0;
  for (int r = nt_ref(nt, bg, "rescue_clause"); r >= 0; r = nt_ref(nt, r, "subsequent")) {
    if (nt_kind(nt, r) != NK_RescueNode) return 0;
    int st = nt_ref(nt, r, "statements");
    if (st < 0 || !ph_reaches(nt, st, names, 0)) continue;
    if (ph_needs_handler(nt, st, 0)) return 0;
    int ref = nt_ref(nt, r, "reference");
    if (ref >= 0 && (nt_kind(nt, ref) != NK_LocalVariableTargetNode || nt_int(nt, ref, "depth", 0) != 0)) return 0;
    any = 1;
  }
  if (!any) return 0;
  int after[16], na = 0;
  for (int r = nt_ref(nt, bg, "rescue_clause"); r >= 0 && na < 16; r = nt_ref(nt, r, "subsequent")) {
    int st = nt_ref(nt, r, "statements");
    if (st < 0 || !ph_reaches(nt, st, names, 0)) continue;
    char mname[64];
    snprintf(mname, sizeof mname, "__ph_rs_%d", r);
    scope_local_intern(comp_scope_of(c, bg), mname);
    /* m = nil, ahead of the begin */
    int w0 = ph_new_lvar(c, nt, "LocalVariableWriteNode", mname, bg, blk), nil0 = nt_new_node(nt, "NilNode");
    if (w0 < 0 || nil0 < 0) return 0;
    comp_stamp_nodes_from(c, nil0, bg);
    nt_node_set_ref(nt, w0, "value", nil0);
    SP_VEC_ENSURE(*out, *cout, *nout + 1, 16);
    (*out)[(*nout)++] = w0;
    /* the clause: m = e (or true) */
    int ref = nt_ref(nt, r, "reference");
    int mv;
    if (ref >= 0) {
      mv = ph_new_lvar(c, nt, "LocalVariableReadNode", nt_str(nt, ref, "name"), r, blk);
    } else {
      int base = nt->count;
      mv = nt_new_node(nt, "TrueNode");
      if (mv >= 0) comp_stamp_nodes_from(c, base, r);
    }
    int w1 = ph_new_lvar(c, nt, "LocalVariableWriteNode", mname, r, blk);
    int base = nt->count, ns = nt_new_node(nt, "StatementsNode");
    if (mv < 0 || w1 < 0 || ns < 0) return 0;
    comp_stamp_nodes_from(c, base, r);
    nt_node_set_ref(nt, w1, "value", mv);
    nt_node_set_arr(nt, ns, "body", &w1, 1);
    nt_node_set_ref(nt, r, "statements", ns);
    /* if m; C; end, after the begin */
    int rd = ph_new_lvar(c, nt, "LocalVariableReadNode", mname, r, blk);
    base = nt->count;
    int ifn = nt_new_node(nt, "IfNode");
    if (rd < 0 || ifn < 0) return 0;
    comp_stamp_nodes_from(c, base, r);
    nt_node_set_ref(nt, ifn, "predicate", rd);
    nt_node_set_ref(nt, ifn, "statements", st);
    nt_node_set_int(nt, ifn, "node_line", nt_int(nt, st, "node_line", 0));
    nt_node_set_int(nt, ifn, "node_file", nt_int(nt, st, "node_file", 0));
    after[na++] = ifn;
    for (int round = 0; round < 16; round++) if (!ph_stmts(c, nt, names, st, blk)) break;
  }
  SP_VEC_ENSURE(*out, *cout, *nout + 1 + na, 16);
  (*out)[(*nout)++] = bg;
  for (int i = 0; i < na; i++) (*out)[(*nout)++] = after[i];
  return 1;
}
/* a node whose operands ph_ops lists: a call, an Array literal, an interpolation */
static int ph_operand_holder(const NodeTable *nt, int n) {
  NodeKind k = n >= 0 ? nt_kind(nt, n) : NK_NONE;
  return k == NK_CallNode || k == NK_ArrayNode || k == NK_InterpolatedStringNode || k == NK_InterpolatedSymbolNode;
}
/* Does a begin's body leave it some other way than by its end or an exception: return, break, next, redo, retry, a
   throw, or a closure (which might)? Then an ensure cannot move past it. */
static int ph_jumps(const NodeTable *nt, int n, int depth) {
  if (n < 0 || depth > 400) return 0;
  NodeKind k = nt_kind(nt, n);
  if (k == NK_ReturnNode || k == NK_BreakNode || k == NK_NextNode || k == NK_RedoNode || k == NK_RetryNode ||
      k == NK_DefNode || k == NK_BlockNode || k == NK_LambdaNode || k == NK_YieldNode) return 1;
  if (k == NK_CallNode) {
    const char *cn = nt_str(nt, n, "name");
    if (cn && (sp_streq(cn, "throw") || sp_streq(cn, "exit") || sp_streq(cn, "exit!") || sp_streq(cn, "abort"))) return 1;
  }
  int ch;
  for (NtChildIter it = nt_children(nt, n); nt_child_next(nt, &it, &ch); ) if (ph_jumps(nt, ch, depth + 1)) return 1;
  return 0;
}
/* a local's read or write made for the statement like: the scope and class body of like, the block's declaration */
static int ph_lvar(Compiler *c, NodeTable *nt, int write, const char *name, int value, int like, int blk) {
  int base = nt->count;
  int n = write ? ast_lvar_write(nt, name, value) : ast_lvar_read(nt, name);
  if (n < 0) return -1;
  comp_stamp_nodes_from(c, base, like);
  nt_node_set_int(nt, n, "node_line", nt_int(nt, like, "node_line", 0));
  nt_node_set_int(nt, n, "node_file", nt_int(nt, like, "node_file", 0));
  if (blk >= 0 && (nt_kind(nt, blk) == NK_BlockNode || nt_kind(nt, blk) == NK_LambdaNode)) nt_node_set_int(nt, n, "decl", blk);
  return n;
}
/* `if (or unless) <pred> then <one statement> end` for the statement like */
static int ph_guard(Compiler *c, NodeTable *nt, int unless, int pred, int stmt, int like) {
  int base = nt->count;
  int st = ast_stmts(nt, &stmt, 1), g = nt_new_node(nt, unless ? "UnlessNode" : "IfNode");
  if (st < 0 || g < 0) return -1;
  comp_stamp_nodes_from(c, base, like);
  nt_node_set_ref(nt, g, "predicate", pred);
  nt_node_set_ref(nt, g, "statements", st);
  nt_node_set_int(nt, g, "node_line", nt_int(nt, like, "node_line", 0));
  nt_node_set_int(nt, g, "node_file", nt_int(nt, like, "node_file", 0));
  return g;
}
/* the write w moved into a begin used as its value: the last statement of its body (its else's, where it has one) and
   of each rescue clause written instead; 0 where one is empty */
static int ph_begin_write(Compiler *c, NodeTable *nt, int w, int bg, int blk) {
  int lists[17], nl = 0;
  int el = nt_ref(nt, bg, "else_clause");
  int main = el >= 0 ? nt_ref(nt, el, "statements") : nt_ref(nt, bg, "statements");
  lists[nl++] = main;
  for (int r = nt_ref(nt, bg, "rescue_clause"); r >= 0 && nl < 17; r = nt_ref(nt, r, "subsequent")) {
    if (nt_kind(nt, r) != NK_RescueNode) return 0;
    lists[nl++] = nt_ref(nt, r, "statements");
  }
  for (int i = 0; i < nl; i++) {
    int bc = 0;
    if (lists[i] < 0 || nt_kind(nt, lists[i]) != NK_StatementsNode || (nt_arr(nt, lists[i], "body", &bc), bc <= 0)) return 0;
  }
  for (int i = 0; i < nl; i++) {
    int bc = 0; const int *body = nt_arr(nt, lists[i], "body", &bc);
    int last = body[bc - 1];
    int nw = i == 0 ? w : ph_lvar(c, nt, 1, nt_str(nt, w, "name"), last, w, blk);
    if (nw < 0) return 0;
    if (i == 0) nt_node_set_ref(nt, w, "value", last);
    else nt_node_set_int(nt, nw, "depth", nt_int(nt, w, "depth", 0));
    int *nb = sp_xmalloc(sizeof(int) * (size_t)bc);
    memcpy(nb, nt_arr(nt, lists[i], "body", &bc), sizeof(int) * (size_t)bc);
    nb[bc - 1] = nw;
    nt_node_set_arr(nt, lists[i], "body", nb, bc);
    free(nb);
  }
  return 1;
}
/* `begin B ensure E end` (B with no other way out than its end or an exception) with E that may park:
   `x = nil; begin B rescue Exception => e; x = e end; E; raise x if x`. Appends the statements to out. */
static int ph_ensure_out(Compiler *c, NodeTable *nt, ANameHash *names, int bg, int blk, int **out, int *nout, int *cout) {
  int en = nt_ref(nt, bg, "ensure_clause");
  int es = en >= 0 ? nt_ref(nt, en, "statements") : -1;
  if (es < 0 || nt_kind(nt, es) != NK_StatementsNode || !ph_reaches(nt, es, names, 0) || ph_needs_handler(nt, es, 0) || ph_jumps(nt, es, 0)) return 0;
  /* (the begin's other parts, which run ahead of E) */
  if (ph_jumps(nt, nt_ref(nt, bg, "statements"), 0) || ph_jumps(nt, nt_ref(nt, bg, "rescue_clause"), 0) || ph_jumps(nt, nt_ref(nt, bg, "else_clause"), 0)) return 0;
  char xn[64], en_[64];
  snprintf(xn, sizeof xn, "__ph_ex_%d", bg); snprintf(en_, sizeof en_, "__ph_ee_%d", bg);
  scope_local_intern(comp_scope_of(c, bg), xn); scope_local_intern(comp_scope_of(c, bg), en_);
  int base = nt->count;
  int nil0 = nt_new_node(nt, "NilNode");
  if (nil0 < 0) return 0;
  comp_stamp_nodes_from(c, base, bg);
  int w0 = ph_lvar(c, nt, 1, xn, nil0, bg, blk);
  /* the begin without its ensure, in one that holds what it raises */
  nt_node_set_ref(nt, bg, "ensure_clause", -1);
  int rd_e = ph_lvar(c, nt, 0, en_, -1, bg, blk);
  int wx = ph_lvar(c, nt, 1, xn, rd_e, bg, blk);
  base = nt->count;
  int inner = ast_stmts(nt, &bg, 1), rs_st = ast_stmts(nt, &wx, 1), cls = ast_const_read(nt, "Exception");
  int rs = nt_new_node(nt, "RescueNode"), tgt = nt_new_node(nt, "LocalVariableTargetNode"), outer = nt_new_node(nt, "BeginNode");
  if (w0 < 0 || rd_e < 0 || wx < 0 || inner < 0 || rs_st < 0 || cls < 0 || rs < 0 || tgt < 0 || outer < 0) return 0;
  comp_stamp_nodes_from(c, base, bg);
  nt_node_set_str(nt, tgt, "name", en_);
  if (blk >= 0 && (nt_kind(nt, blk) == NK_BlockNode || nt_kind(nt, blk) == NK_LambdaNode)) nt_node_set_int(nt, tgt, "decl", blk);
  nt_node_set_arr(nt, rs, "exceptions", &cls, 1);
  nt_node_set_ref(nt, rs, "reference", tgt);
  nt_node_set_ref(nt, rs, "statements", rs_st);
  nt_node_set_ref(nt, outer, "statements", inner);
  nt_node_set_ref(nt, outer, "rescue_clause", rs);
  long long ln = nt_int(nt, bg, "node_line", 0), fl = nt_int(nt, bg, "node_file", 0);
  int nodes[6] = { rs, tgt, outer, cls, inner, rs_st };
  for (int i = 0; i < 6; i++) { nt_node_set_int(nt, nodes[i], "node_line", ln); nt_node_set_int(nt, nodes[i], "node_file", fl); }
  /* raise x if x */
  int rd_x = ph_lvar(c, nt, 0, xn, -1, bg, blk), rd_x2 = ph_lvar(c, nt, 0, xn, -1, bg, blk);
  base = nt->count;
  int ra = ast_args(nt, &rd_x2, 1), rc = ra >= 0 ? ast_call(nt, -1, "raise", ra) : -1;
  if (rd_x < 0 || rd_x2 < 0 || rc < 0) return 0;
  comp_stamp_nodes_from(c, base, bg);
  nt_mark_builtin_call(nt, rc);
  nt_node_set_int(nt, rc, "node_line", ln); nt_node_set_int(nt, rc, "node_file", fl);
  int rr = ph_guard(c, nt, 0, rd_x, rc, bg);
  if (rr < 0) return 0;
  int ec = 0; const int *eb = nt_arr(nt, es, "body", &ec);
  SP_VEC_ENSURE(*out, *cout, *nout + 3 + ec, 16);
  (*out)[(*nout)++] = w0;
  (*out)[(*nout)++] = outer;
  eb = nt_arr(nt, es, "body", &ec);
  for (int i = 0; i < ec; i++) (*out)[(*nout)++] = eb[i];
  (*out)[(*nout)++] = rr;
  return 1;
}
/* a closure in n (which could read a local while n runs) */
static int ph_reaches_closure(const NodeTable *nt, int n, int depth) {
  if (n < 0 || depth > 400) return 0;
  NodeKind k = nt_kind(nt, n);
  if (k == NK_BlockNode || k == NK_LambdaNode || k == NK_DefNode) return 1;
  int ch;
  for (NtChildIter it = nt_children(nt, n); nt_child_next(nt, &it, &ch); ) if (ph_reaches_closure(nt, ch, depth + 1)) return 1;
  return 0;
}
/* `case v when a, b then X when c then Y else Z end` whose branch may park (and not its subject or conditions):
   `t = v` ahead of it, the case an if/elsif chain of `a === t || b === t` (a subject-less case: the conditions
   themselves), its else the last arm. Answers the chain (its value is the case's), the subject's write in *pre. */
static int ph_case_chain(Compiler *c, NodeTable *nt, ANameHash *names, int cs, int blk, int *pre) {
  *pre = -1;
  int subj = nt_ref(nt, cs, "predicate");
  if (subj >= 0 && ph_reaches(nt, subj, names, 0)) return -1;
  int wc = 0; const int *ws = nt_arr(nt, cs, "conditions", &wc);
  if (wc <= 0 || wc > 64) return -1;
  int whens[64];
  for (int i = 0; i < wc; i++) {
    whens[i] = ws[i];
    if (nt_kind(nt, ws[i]) != NK_WhenNode) return -1;
    int cc = 0; const int *cv = nt_arr(nt, ws[i], "conditions", &cc);
    if (cc <= 0) return -1;
    for (int j = 0; j < cc; j++) if (nt_kind(nt, cv[j]) == NK_SplatNode || ph_reaches(nt, cv[j], names, 0)) return -1;
  }
  char tn[64];
  snprintf(tn, sizeof tn, "__ph_cs_%d", cs);
  if (subj >= 0) {
    scope_local_intern(comp_scope_of(c, cs), tn);
    *pre = ph_lvar(c, nt, 1, tn, subj, cs, blk);
    if (*pre < 0) return -1;
  }
  int next = nt_ref(nt, cs, "else_clause");   /* (the chain built from its end) */
  for (int i = wc - 1; i >= 0; i--) {
    int cc = 0; const int *cv = nt_arr(nt, whens[i], "conditions", &cc);
    int cond = -1;
    for (int j = cc - 1; j >= 0; j--) {
      cv = nt_arr(nt, whens[i], "conditions", &cc);
      int test = subj >= 0 ? pi_call(c, nt, cv[j], "===", ph_lvar(c, nt, 0, tn, -1, cs, blk), cs) : cv[j];
      if (test < 0) return -1;
      if (cond < 0) cond = test;
      else {
        int base = nt->count, orn = nt_new_node(nt, "OrNode");
        if (orn < 0) return -1;
        comp_stamp_nodes_from(c, base, cs);
        nt_node_set_ref(nt, orn, "left", test); nt_node_set_ref(nt, orn, "right", cond);
        cond = orn;
      }
    }
    int st = nt_ref(nt, whens[i], "statements");
    int base = nt->count;
    if (st < 0) st = ast_stmts(nt, NULL, 0);
    int ifn = nt_new_node(nt, "IfNode");
    if (st < 0 || ifn < 0) return -1;
    comp_stamp_nodes_from(c, base, cs);
    nt_node_set_ref(nt, ifn, "predicate", cond);
    nt_node_set_ref(nt, ifn, "statements", st);
    if (next >= 0) nt_node_set_ref(nt, ifn, "subsequent", next);
    nt_node_set_int(nt, ifn, "node_line", nt_int(nt, whens[i], "node_line", 0));
    nt_node_set_int(nt, ifn, "node_file", nt_int(nt, whens[i], "node_file", 0));
    next = ifn;
  }
  /* (the case node holds nothing now: no orphan answers for the arms' parents) */
  nt_node_set_arr(nt, cs, "conditions", NULL, 0);
  nt_node_set_ref(nt, cs, "else_clause", -1);
  nt_node_set_ref(nt, cs, "predicate", -1);
  return next;
}
/* a break that leaves the block itself (not one of a loop inside it) */
static int ph_own_break(const NodeTable *nt, int n, int depth) {
  if (n < 0 || depth > 400) return 0;
  NodeKind k = nt_kind(nt, n);
  if (k == NK_BreakNode) return 1;
  if (k == NK_WhileNode || k == NK_UntilNode || k == NK_BlockNode || k == NK_LambdaNode || k == NK_DefNode) return 0;
  int ch;
  for (NtChildIter it = nt_children(nt, n); nt_child_next(nt, &it, &ch); ) if (ph_own_break(nt, ch, depth + 1)) return 1;
  return 0;
}
/* `m(args) { |x| B }` (m may park): `t = proc { |x| B }` ahead of it, the call given `&t`. A rewind re-issues the call
   with the same Proc, whose cells hold what B wrote, where a re-made block would have new ones. Not for a block whose
   body breaks out of the call (a proc's break is another thing). Answers the write of t, or -1. */
static int ph_block_out(Compiler *c, NodeTable *nt, int call, int blk_owner) {
  int bk = nt_ref(nt, call, "block");
  if (bk < 0 || nt_kind(nt, bk) != NK_BlockNode) return -1;
  if (ph_own_break(nt, nt_ref(nt, bk, "body"), 0)) return -1;
  char tn[64];
  snprintf(tn, sizeof tn, "__ph_pb_%d", call);
  scope_local_intern(comp_scope_of(c, call), tn);
  int base = nt->count;
  int pc = ast_call(nt, -1, "proc", -1), ba = nt_new_node(nt, "BlockArgumentNode");
  if (pc < 0 || ba < 0) return -1;
  comp_stamp_nodes_from(c, base, call);
  nt_mark_builtin_call(nt, pc);
  nt_node_set_ref(nt, pc, "block", bk);
  long long ln = nt_int(nt, call, "node_line", 0), fl = nt_int(nt, call, "node_file", 0);
  nt_node_set_int(nt, pc, "node_line", ln); nt_node_set_int(nt, pc, "node_file", fl);
  nt_node_set_int(nt, ba, "node_line", ln); nt_node_set_int(nt, ba, "node_file", fl);
  int w = ph_lvar(c, nt, 1, tn, pc, call, blk_owner), rd = ph_lvar(c, nt, 0, tn, -1, call, blk_owner);
  if (w < 0 || rd < 0) return -1;
  nt_node_set_ref(nt, ba, "expression", rd);
  nt_node_set_ref(nt, call, "block", ba);
  /* (the call runs its target's proc-form clone, not a splice of it: a rewind re-issues the call into the clone's
     frame, where a splice has no frame of its own to re-enter) */
  nt_node_set_int(nt, call, "park_pf", 1);
  return w;
}
/* one StatementsNode's park sites, one round: a statement's call that may park has its operands that are not plain
   reads moved into temps ahead of it (a rewind re-issues the call: they must not run again); a statement's call that
   does not park but has an operand that may, the operands up to the last such moved likewise (then a statement of
   its own, the next round's); in Ruby's order of evaluation both ways */
static int ph_stmts(Compiler *c, NodeTable *nt, ANameHash *names, int st, int blk) {
  int bc = 0;
  nt_arr(nt, st, "body", &bc);
  if (bc <= 0) return 0;
  int changed = 0, *nb = NULL, nnb = 0, cnb = 0;
  /* (the list's parent, once: a loop's body throws its last statement's value away too) */
  int lp0 = comp_parent_map(c)[st];
  int in_loop = lp0 >= 0 && (nt_kind(nt, lp0) == NK_WhileNode || nt_kind(nt, lp0) == NK_UntilNode);
  for (int i = 0; i < bc; i++) {
    int s = nt_arr(nt, st, "body", &bc)[i];   /* (re-read: new nodes may move the arrays) */
    int call = -1;
    NodeKind sk = nt_kind(nt, s);
    /* (a statement whose value goes unused: not the list's last, unless a loop's body holds the list) */
    int unused = i + 1 < bc || in_loop;
    /* a park in an ensure clause: the ensure past its begin, the exception held and raised again */
    if (sk == NK_BeginNode && nt_ref(nt, s, "ensure_clause") >= 0 && unused && ph_ensure_out(c, nt, names, s, blk, &nb, &nnb, &cnb)) { changed++; continue; }
    /* a rescue clause that may park, out of its begin */
    if (sk == NK_BeginNode && nt_ref(nt, s, "rescue_clause") >= 0 && unused && ph_rescue_out(c, nt, names, s, blk, &nb, &nnb, &cnb)) { changed++; continue; }
    /* `x = begin ... end` that may park: the write into its body's (or else's) and each clause's last statement */
    if (sk == NK_LocalVariableWriteNode && nt_kind(nt, nt_ref(nt, s, "value")) == NK_BeginNode && ph_reaches(nt, nt_ref(nt, s, "value"), names, 0)) {
      int bgv = nt_ref(nt, s, "value");
      if (ph_begin_write(c, nt, s, bgv, blk)) {
        SP_VEC_ENSURE(nb, cnb, nnb + 1, 16);
        nb[nnb++] = bgv;
        changed++;
        continue;
      }
    }
    /* `x = a || b` (&&) with b that may park, a not: `x = a; x = b unless x` (if x); `x ||= b`: `x = b unless x`;
       a statement `a || b`: `b unless a` (if a) */
    if (unused && (sk == NK_LocalVariableWriteNode || sk == NK_LocalVariableOrWriteNode || sk == NK_LocalVariableAndWriteNode ||
                   sk == NK_OrNode || sk == NK_AndNode)) {
      int ov = sk == NK_OrNode || sk == NK_AndNode ? s : nt_ref(nt, s, "value");
      NodeKind ok2 = ov >= 0 ? nt_kind(nt, ov) : NK_NONE;
      const char *wn = sk == NK_OrNode || sk == NK_AndNode ? NULL : nt_str(nt, s, "name");
      int depth = sk == NK_OrNode || sk == NK_AndNode ? 0 : (int)nt_int(nt, s, "depth", 0);
      int done = 0;
      if (sk == NK_LocalVariableWriteNode && (ok2 == NK_OrNode || ok2 == NK_AndNode) && depth == 0) {
        int a = nt_ref(nt, ov, "left"), b2 = nt_ref(nt, ov, "right");
        if (ph_reaches(nt, b2, names, 0) && !ph_reaches(nt, a, names, 0)) {
          nt_node_set_ref(nt, s, "value", a);
          int pr = ph_lvar(c, nt, 0, wn, -1, s, blk), w2 = ph_lvar(c, nt, 1, wn, b2, s, blk);
          int g = pr >= 0 && w2 >= 0 ? ph_guard(c, nt, ok2 == NK_OrNode, pr, w2, s) : -1;
          if (g >= 0) {
            SP_VEC_ENSURE(nb, cnb, nnb + 2, 16);
            nb[nnb++] = s; nb[nnb++] = g;
            for (int round = 0; round < 16; round++) if (!ph_stmts(c, nt, names, nt_ref(nt, g, "statements"), blk)) break;
            done = 1;
          }
        }
      }
      else if ((sk == NK_LocalVariableOrWriteNode || sk == NK_LocalVariableAndWriteNode) && depth == 0 && ph_reaches(nt, ov, names, 0)) {
        int pr = ph_lvar(c, nt, 0, wn, -1, s, blk), w2 = ph_lvar(c, nt, 1, wn, ov, s, blk);
        int g = pr >= 0 && w2 >= 0 ? ph_guard(c, nt, sk == NK_LocalVariableOrWriteNode, pr, w2, s) : -1;
        if (g >= 0) {
          SP_VEC_ENSURE(nb, cnb, nnb + 1, 16);
          nb[nnb++] = g;
          for (int round = 0; round < 16; round++) if (!ph_stmts(c, nt, names, nt_ref(nt, g, "statements"), blk)) break;
          done = 1;
        }
      }
      else if (sk == NK_OrNode || sk == NK_AndNode) {
        int a = nt_ref(nt, s, "left"), b2 = nt_ref(nt, s, "right");
        if (ph_reaches(nt, b2, names, 0) && !ph_reaches(nt, a, names, 0)) {
          int g = ph_guard(c, nt, sk == NK_OrNode, a, b2, s);
          if (g >= 0) {
            SP_VEC_ENSURE(nb, cnb, nnb + 1, 16);
            nb[nnb++] = g;
            for (int round = 0; round < 16; round++) if (!ph_stmts(c, nt, names, nt_ref(nt, g, "statements"), blk)) break;
            done = 1;
          }
        }
      }
      if (done) { changed++; continue; }
    }
    /* a case whose branch may park: an if/elsif chain (as a statement, or as a written value) */
    {
      int cs = sk == NK_CaseNode ? s : (sk == NK_LocalVariableWriteNode && nt_kind(nt, nt_ref(nt, s, "value")) == NK_CaseNode) ? nt_ref(nt, s, "value") : -1;
      if (cs >= 0 && ph_reaches(nt, cs, names, 0)) {
        int pre = -1, chain = ph_case_chain(c, nt, names, cs, blk, &pre);
        if (chain >= 0) {
          SP_VEC_ENSURE(nb, cnb, nnb + 2, 16);
          if (pre >= 0) nb[nnb++] = pre;
          if (cs == s) nb[nnb++] = chain;
          else { nt_node_set_ref(nt, s, "value", chain); nb[nnb++] = s; }
          changed++;
          continue;
        }
      }
    }
    /* `x += f(...)` (a local's) with f that may park: `t = f(...); x += t` (only a closure could see x in between) */
    if (sk == NK_LocalVariableOperatorWriteNode && nt_int(nt, s, "depth", 0) == 0) {
      int ov = nt_ref(nt, s, "value");
      if (ov >= 0 && !ph_plain(nt, ov) && ph_reaches(nt, ov, names, 0) && !ph_reaches_closure(nt, ov, 0)) {
        char tname[64];
        snprintf(tname, sizeof tname, "__ph_ow_%d", s);
        scope_local_intern(comp_scope_of(c, s), tname);
        int tw = ph_lvar(c, nt, 1, tname, ov, s, blk), rd = ph_lvar(c, nt, 0, tname, -1, s, blk);
        if (tw >= 0 && rd >= 0) {
          nt_node_set_ref(nt, s, "value", rd);
          SP_VEC_ENSURE(nb, cnb, nnb + 2, 16);
          nb[nnb++] = tw; nb[nnb++] = s;
          changed++;
          continue;
        }
      }
    }
    /* `v = c ? A : B` whose branch may park: `if c then v = A else v = B end` */
    if (sk == NK_LocalVariableWriteNode) {
      int iv = nt_ref(nt, s, "value");
      NodeKind ik = iv >= 0 ? nt_kind(nt, iv) : NK_NONE;
      if ((ik == NK_IfNode || ik == NK_UnlessNode) && ph_reaches(nt, iv, names, 0) &&
          !ph_reaches(nt, nt_ref(nt, iv, "predicate"), names, 0) && ph_branch_write(c, nt, s, iv, 1, blk)) {
        SP_VEC_ENSURE(nb, cnb, nnb + 1, 16);
        nb[nnb++] = iv;
        changed++;
        continue;
      }
    }
    if (ph_operand_holder(nt, s)) call = s;
    else if ((sk == NK_LocalVariableWriteNode || sk == NK_InstanceVariableWriteNode) && ph_operand_holder(nt, nt_ref(nt, s, "value"))) call = nt_ref(nt, s, "value");
    else if (sk == NK_ReturnNode) {
      int ra = nt_ref(nt, s, "arguments"), rc = 0;
      const int *rv = ra >= 0 ? nt_arr(nt, ra, "arguments", &rc) : NULL;
      if (rc == 1 && ph_operand_holder(nt, rv[0])) call = rv[0];
    }
    PhOp ops[24]; int nops = 0, upto = -1;
    if (call >= 0 && (nt_kind(nt, call) == NK_ArrayNode || nt_ref(nt, call, "block") < 0 ||
                      nt_kind(nt, nt_ref(nt, call, "block")) == NK_BlockArgumentNode) && ph_ops(nt, call, ops, 24, &nops)) {
      const char *nm = nt_str(nt, call, "name");
      /* (a setter, an index write or an operator parks as an operand's statement only: its value is the assigned
         one, which codegen keeps) */
      size_t nl = nm ? strlen(nm) : 0;
      int ident = nm && nl && (nm[0] == '_' || (nm[0] >= 'a' && nm[0] <= 'z') || (nm[0] >= 'A' && nm[0] <= 'Z')) && nm[nl - 1] != '=';
      if (ident && (anh_has(names, nm) || pk_is_fiber_yield(nt, call))) upto = nops - 1;
      else for (int j = nops - 1; j >= 0; j--) if (ph_reaches(nt, ph_get(nt, ops[j]), names, 0)) { upto = j; break; }
    }
    for (int j = 0; j <= upto; j++) {
      int val = ph_get(nt, ops[j]);
      if (ph_plain(nt, val)) continue;
      char tname[64];
      snprintf(tname, sizeof tname, "__ph_%d_%d", call, j);
      int base = nt->count;
      int tw = nt_new_node(nt, "LocalVariableWriteNode"), rd = nt_new_node(nt, "LocalVariableReadNode");
      if (tw < 0 || rd < 0) break;
      comp_stamp_nodes_from(c, base, call);   /* (the call's scope and class body) */
      scope_local_intern(comp_scope_of(c, call), tname);
      nt_node_set_str(nt, tw, "name", tname); nt_node_set_ref(nt, tw, "value", val);
      nt_node_set_str(nt, rd, "name", tname);
      long long ln = nt_int(nt, val, "node_line", 0), fl = nt_int(nt, val, "node_file", 0);
      nt_node_set_int(nt, tw, "node_line", ln); nt_node_set_int(nt, tw, "node_file", fl);
      nt_node_set_int(nt, rd, "node_line", ln); nt_node_set_int(nt, rd, "node_file", fl);
      /* (in a block, a declaration of the block's own; the name, unique to the call, needs no slot of its tag) */
      if (blk >= 0 && (nt_kind(nt, blk) == NK_BlockNode || nt_kind(nt, blk) == NK_LambdaNode)) {
        nt_node_set_int(nt, tw, "decl", blk); nt_node_set_int(nt, rd, "decl", blk);
      }
      ph_set(nt, ops[j], rd);
      SP_VEC_ENSURE(nb, cnb, nnb + 1, 16);
      nb[nnb++] = tw;
      changed++;
    }
    SP_VEC_ENSURE(nb, cnb, nnb + 1, 16);
    nb[nnb++] = s;
  }
  if (changed) nt_node_set_arr(nt, st, "body", nb, nnb);
  free(nb);
  return changed;
}
static int ph_walk(Compiler *c, NodeTable *nt, ANameHash *names, int n, int blk, int depth) {
  if (n < 0 || depth > 2000) return 0;
  NodeKind k = nt_kind(nt, n);
  if (k == NK_ClassNode || k == NK_ModuleNode || k == NK_SingletonClassNode || k == NK_ProgramNode ||
      k == NK_DefNode || k == NK_BlockNode || k == NK_LambdaNode) blk = n;
  int changed = 0, ch;
  int kids[64], nk = 0;
  for (NtChildIter it = nt_children(nt, n); nt_child_next(nt, &it, &ch); ) {
    if (nk < 64) kids[nk++] = ch;
    else changed += ph_walk(c, nt, names, ch, blk, depth + 1);
  }
  for (int i = 0; i < nk; i++) changed += ph_walk(c, nt, names, kids[i], blk, depth + 1);
  if (k == NK_StatementsNode)
    for (int round = 0; round < 16; round++) { int d = ph_stmts(c, nt, names, n, blk); changed += d; if (!d) break; }
  return changed;
}
static void ph_park_names(NodeTable *nt, ANameHash *names) {
  for (int round = 0; round < 64; round++) {
    int grew = 0;
    NT_FOREACH_KIND(nt, NK_DefNode, d) {
      const char *dn = nt_str(nt, d, "name");
      if (!dn || anh_has(names, dn)) continue;
      if (ph_reaches(nt, nt_ref(nt, d, "body"), names, 0)) { anh_add(names, dn); grew = 1; }
    }
    if (!anh_has(names, "call")) {
      NT_FOREACH_KIND(nt, NK_BlockNode, b) if (ph_reaches(nt, nt_ref(nt, b, "body"), names, 0)) { anh_add(names, "call"); anh_add(names, "__yield__"); grew = 1; break; }
    }
    if (!grew) break;
  }
}
int desugar_park_hoist(Compiler *c) {
  if (!g_stackless_fibers) return 0;
  NodeTable *nt = (NodeTable *)c->nt;
  /* the names that may reach a park: defs whose bodies call one, to a fixpoint (a block that reaches one makes the
     names that run blocks -- call, and yield as __yield__ -- reach one) */
  ANameHash names; memset(&names, 0, sizeof names);
  ph_park_names(nt, &names);
  ph_names_cur = &names;
  ANameHash bidefs; memset(&bidefs, 0, sizeof bidefs);
  NT_FOREACH_KIND(nt, NK_DefNode, d) {
    const char *dn = nt_str(nt, d, "name");
    if (dn && nt_int(nt, d, "node_bi", 0) && !anh_has(&bidefs, dn)) anh_add(&bidefs, dn);
  }
  ph_bi_defs = &bidefs;
  int changed = 0, nprog = 0;
  /* (every file's program: a required file's tree is a program of its own) */
  { int np = 0; const int *pv = nt_nodes_of_kind(nt, NK_ProgramNode, &np);
    int *progs = sp_xmalloc(sizeof(int) * (size_t)(np > 0 ? np : 1)); memcpy(progs, pv, sizeof(int) * (size_t)np); nprog = np;
    for (int i = 0; i < nprog; i++) changed += ph_walk(c, nt, &names, progs[i], -1, 0);
    free(progs); }
  ph_names_cur = NULL; ph_bi_defs = NULL;
  anh_free(&names); anh_free(&bidefs);
  return changed;
}


/* ---- desugar_park_iters (--stackless-fibers, on the settled types) ------------------------------------------------
   A builtin iterator whose block may park -- Array#each / each_with_index / map / select, Integer#times, Hash#each,
   an Integer Range's each -- becomes a while loop in the function, so a site in its block is a statement of the
   function's (codegen inlines such a block into a C loop whose state no record holds). The receiver is evaluated
   once, the index steps ahead of the body (a `next` goes on to the next element), the block's own locals are nil
   again at each element (a block's locals are fresh at each call), and the block's value collects for map and
   select. Not for a block with redo or retry, with break or next where it gives a value the loop cannot (map,
   select, or an each whose value is used), with numbered or destructured parameters, or for a receiver whose class
   the program reopens with that method. Answers whether anything changed: the fixpoint runs again for the temps. */
static int pi_has(const NodeTable *nt, int n, NodeKind k1, NodeKind k2, int in_closure_too, int depth) {
  if (n < 0 || depth > 400) return 0;
  NodeKind k = nt_kind(nt, n);
  if (k == k1 || k == k2) return 1;
  if (!in_closure_too && (k == NK_BlockNode || k == NK_LambdaNode || k == NK_DefNode || k == NK_WhileNode || k == NK_UntilNode)) return 0;
  int ch;
  for (NtChildIter it = nt_children(nt, n); nt_child_next(nt, &it, &ch); ) if (pi_has(nt, ch, k1, k2, in_closure_too, depth + 1)) return 1;
  return 0;
}
/* the body's locals of the outer scopes one block nearer: depth past the blocks between it and the body, less one;
   a declaration of the block's own (decl) is the enclosing block's now */
static void pi_lift(NodeTable *nt, int n, int lvl, int blk, int outer, int depth) {
  if (n < 0 || depth > 400) return;
  NodeKind k = nt_kind(nt, n);
  if (k == NK_LocalVariableReadNode || k == NK_LocalVariableWriteNode || k == NK_LocalVariableTargetNode ||
      k == NK_LocalVariableOperatorWriteNode || k == NK_LocalVariableOrWriteNode || k == NK_LocalVariableAndWriteNode) {
    long long d = nt_int(nt, n, "depth", 0);
    if (d > lvl) nt_node_set_int(nt, n, "depth", d - 1);
  }
  if (nt_int(nt, n, "decl", -1) == blk) nt_node_set_int(nt, n, "decl", outer);
  int inner = k == NK_BlockNode || k == NK_LambdaNode;
  int ch;
  for (NtChildIter it = nt_children(nt, n); nt_child_next(nt, &it, &ch); ) pi_lift(nt, ch, lvl + inner, blk, outer, depth + 1);
}
static int pi_call(Compiler *c, NodeTable *nt, int recv, const char *name, int arg, int like) {
  int base = nt->count;
  int args = arg >= 0 ? ast_args(nt, &arg, 1) : -1;
  int call = ast_call(nt, recv, name, args);
  if (call < 0) return -1;
  comp_stamp_nodes_from(c, base, like);
  nt_node_set_int(nt, call, "node_line", nt_int(nt, like, "node_line", 0));
  nt_node_set_int(nt, call, "node_file", nt_int(nt, like, "node_file", 0));
  return call;
}
static int pi_int(Compiler *c, NodeTable *nt, long long v, int like) {
  int base = nt->count, n = ast_int(nt, v);
  if (n >= 0) comp_stamp_nodes_from(c, base, like);
  return n;
}
/* the block's required parameters' names (1 or 2 of them, nothing else), or 0 */
static int pi_params(const NodeTable *nt, int blk, const char **pn, int want) {
  int bp = nt_ref(nt, blk, "parameters");
  if (bp < 0 || nt_kind(nt, bp) != NK_BlockParametersNode) return 0;
  int lc = 0; nt_arr(nt, bp, "locals", &lc);
  int ps = nt_ref(nt, bp, "parameters");
  if (lc || ps < 0) return 0;
  int rc = 0; const int *rq = nt_arr(nt, ps, "requireds", &rc);
  int oc = 0, pc = 0, kc = 0;
  nt_arr(nt, ps, "optionals", &oc); nt_arr(nt, ps, "posts", &pc); nt_arr(nt, ps, "keywords", &kc);
  if (rc != want || oc || pc || kc || nt_ref(nt, ps, "rest") >= 0 || nt_ref(nt, ps, "keyword_rest") >= 0 || nt_ref(nt, ps, "block") >= 0) return 0;
  for (int i = 0; i < rc; i++) {
    if (nt_kind(nt, rq[i]) != NK_RequiredParameterNode || !nt_str(nt, rq[i], "name")) return 0;
    pn[i] = nt_str(nt, rq[i], "name");
  }
  return 1;
}
/* the block's own locals besides its parameters (its "locals" list, comma-separated), each reset to nil */
static int pi_resets(Compiler *c, NodeTable *nt, int blk, const char **pn, int npn, int like, int outer, int *out, int cap) {
  const char *ls = nt_str(nt, blk, "locals");
  int n = 0;
  for (const char *q = ls ? ls : ""; *q && n < cap; ) {
    const char *e = strchr(q, ',');
    size_t len = e ? (size_t)(e - q) : strlen(q);
    char nm[256];
    if (len > 0 && len < sizeof nm) {
      memcpy(nm, q, len); nm[len] = 0;
      int is_param = 0;
      for (int i = 0; i < npn; i++) if (sp_streq(pn[i], nm)) is_param = 1;
      if (!is_param) {
        int base = nt->count, nil0 = nt_new_node(nt, "NilNode");
        if (nil0 >= 0) { comp_stamp_nodes_from(c, base, like); int w = ph_lvar(c, nt, 1, nm, nil0, like, outer); if (w >= 0) out[n++] = w; }
      }
    }
    q = e ? e + 1 : q + len;
  }
  return n;
}
/* does a closure in n (nested in the block) read or write one of the block's own variables -- its parameters or its
   locals? Each element's closure would then share the one variable a loop has, where each call of the block had its
   own (a child the block starts that reads `i` later, say) */
static int pi_closure_refs(const NodeTable *nt, int n, const char **own, int nown, int lvl, int depth) {
  if (n < 0 || depth > 400) return 0;
  NodeKind k = nt_kind(nt, n);
  if (k == NK_DefNode) return 0;
  if (lvl > 0 && (k == NK_LocalVariableReadNode || k == NK_LocalVariableWriteNode || k == NK_LocalVariableTargetNode ||
                  k == NK_LocalVariableOperatorWriteNode || k == NK_LocalVariableOrWriteNode || k == NK_LocalVariableAndWriteNode)) {
    const char *vn = nt_str(nt, n, "name");
    for (int i = 0; vn && i < nown; i++) if (sp_streq(own[i], vn)) return 1;
  }
  if (k == NK_CallNode && lvl > 0) {   /* (binding, eval: every local) */
    const char *cn = nt_str(nt, n, "name");
    if (cn && (sp_streq(cn, "binding") || sp_streq(cn, "eval"))) return 1;
  }
  int inner = k == NK_BlockNode || k == NK_LambdaNode;
  int ch;
  for (NtChildIter it = nt_children(nt, n); nt_child_next(nt, &it, &ch); ) if (pi_closure_refs(nt, ch, own, nown, lvl + inner, depth + 1)) return 1;
  return 0;
}
static unsigned char g_pi_seen[8192];
static int pi_parks(Compiler *c, const NodeTable *nt, ANameHash *names, int n, int depth);
static int pi_rewrite(Compiler *c, NodeTable *nt, ANameHash *names, int st, int i, int s, int call, int wr, int used, int outer, int **nb, int *nnb, int *cnb) {
  const char *nm = nt_str(nt, call, "name");
  int blk = nt_ref(nt, call, "block"), recv = nt_ref(nt, call, "receiver");
  if (!nm || blk < 0 || nt_kind(nt, blk) != NK_BlockNode || recv < 0 || nt_ref(nt, call, "arguments") >= 0) return 0;
  /* (not the library's own code: its iterators stay what every program's are) */
  if (nt_int(nt, call, "node_bi", 0)) return 0;
  int body = nt_ref(nt, blk, "body");
  if (body < 0 || nt_kind(nt, body) != NK_StatementsNode || !ph_reaches(nt, body, names, 0)) return 0;
  memset(g_pi_seen, 0, sizeof g_pi_seen);
  if (!pi_parks(c, nt, names, body, 0)) return 0;   /* (on the settled types: a block that cannot park stays a block) */
  TyKind rt = infer_type(c, recv);
  int is_map = sp_streq(nm, "map") || sp_streq(nm, "collect"), is_sel = sp_streq(nm, "select") || sp_streq(nm, "filter");
  int is_each = sp_streq(nm, "each"), is_ewi = sp_streq(nm, "each_with_index"), is_times = sp_streq(nm, "times");
  int kind = 0;   /* 1 Array, 2 Integer#times, 3 Hash, 4 Range */
  if (ty_is_array(rt) && (is_each || is_ewi || is_map || is_sel) && !cplan_builtin_overridden(c, "Array", nm)) kind = 1;
  else if (rt == TY_INT && is_times && !cplan_builtin_overridden(c, "Integer", "times")) kind = 2;
  else if (ty_is_hash(rt) && is_each && !cplan_builtin_overridden(c, "Hash", "each")) kind = 3;
  else if (ty_is_range(rt) && rt == TY_RANGE && is_each && nt_kind(nt, recv) == NK_RangeNode && !cplan_builtin_overridden(c, "Range", "each")) kind = 4;
  if (!kind) return 0;
  const char *pn[2] = { NULL, NULL };
  int npn = (kind == 3 || is_ewi) ? 2 : 1;
  if (!pi_params(nt, blk, pn, npn)) return 0;
  if (pi_has(nt, body, NK_RedoNode, NK_RetryNode, 1, 0)) return 0;
  {
    const char *own[66]; int nown = 0;
    for (int k = 0; k < npn; k++) own[nown++] = pn[k];
    const char *ls = nt_str(nt, blk, "locals");
    char buf[1024]; snprintf(buf, sizeof buf, "%s", ls ? ls : "");
    for (char *q = buf; *q && nown < 66; ) {
      char *e = strchr(q, ',');
      if (e) *e = 0;
      if (*q) own[nown++] = q;
      if (!e) break;
      q = e + 1;
    }
    if (pi_closure_refs(nt, body, own, nown, 0, 0)) return 0;
  }
  int jumps = pi_has(nt, body, NK_BreakNode, NK_NextNode, 0, 0);
  if (jumps && (is_map || is_sel || used)) return 0;
  if (pi_has(nt, body, NK_BreakNode, NK_BreakNode, 0, 0) && wr >= 0) return 0;
  int bc = 0; nt_arr(nt, body, "body", &bc);
  if ((is_map || is_sel) && bc <= 0) return 0;
  /* names of the temps: the call's */
  char an[64], in[64], en[64], rn[64], kn[64];
  snprintf(an, sizeof an, "__pi_a_%d", call); snprintf(in, sizeof in, "__pi_i_%d", call); snprintf(en, sizeof en, "__pi_e_%d", call);
  snprintf(rn, sizeof rn, "__pi_r_%d", call); snprintf(kn, sizeof kn, "__pi_k_%d", call);
  Scope *sc = comp_scope_of(c, call);
  scope_local_intern(sc, an); scope_local_intern(sc, in); scope_local_intern(sc, en); scope_local_intern(sc, rn); scope_local_intern(sc, kn);
  pi_lift(nt, body, 0, blk, outer >= 0 && (nt_kind(nt, outer) == NK_BlockNode || nt_kind(nt, outer) == NK_LambdaNode) ? outer : -1, 0);
  int pre[8], np = 0;
  /* the receiver once; for a Hash its keys, for a Range its bounds */
  if (kind == 4) {
    int lo = nt_ref(nt, recv, "left"), hi = nt_ref(nt, recv, "right");
    if (lo < 0 || hi < 0) return 0;
    pre[np++] = ph_lvar(c, nt, 1, in, lo, call, outer);
    pre[np++] = ph_lvar(c, nt, 1, en, hi, call, outer);
  } else {
    pre[np++] = ph_lvar(c, nt, 1, an, recv, call, outer);
    if (kind == 3) pre[np++] = ph_lvar(c, nt, 1, kn, pi_call(c, nt, ph_lvar(c, nt, 0, an, -1, call, outer), "keys", -1, call), call, outer);
    if (kind == 2) pre[np++] = ph_lvar(c, nt, 1, en, ph_lvar(c, nt, 0, an, -1, call, outer), call, outer);
    pre[np++] = ph_lvar(c, nt, 1, in, pi_int(c, nt, 0, call), call, outer);
  }
  if (is_map || is_sel) {
    int base = nt->count, arr = ast_array(nt, NULL, 0);
    if (arr < 0) return 0;
    comp_stamp_nodes_from(c, base, call);
    pre[np++] = ph_lvar(c, nt, 1, rn, arr, call, outer);
  }
  /* the condition */
  int cond;
  if (kind == 4) {
    int excl = (nt_int(nt, recv, "flags", 0) & NT_RANGE_EXCLUDE_END) != 0;
    cond = pi_call(c, nt, ph_lvar(c, nt, 0, in, -1, call, outer), excl ? "<" : "<=", ph_lvar(c, nt, 0, en, -1, call, outer), call);
  } else if (kind == 2) {
    cond = pi_call(c, nt, ph_lvar(c, nt, 0, in, -1, call, outer), "<", ph_lvar(c, nt, 0, en, -1, call, outer), call);
  } else {
    int src = ph_lvar(c, nt, 0, kind == 3 ? kn : an, -1, call, outer);
    cond = pi_call(c, nt, ph_lvar(c, nt, 0, in, -1, call, outer), "<", pi_call(c, nt, src, "length", -1, call), call);
  }
  /* the loop's head: the parameters bound, the index stepped, the block's locals reset */
  int head[24], nh = 0;
  int cur = ph_lvar(c, nt, 0, in, -1, call, outer);
  if (kind == 1) {
    head[nh++] = ph_lvar(c, nt, 1, pn[0], pi_call(c, nt, ph_lvar(c, nt, 0, an, -1, call, outer), "[]", cur, call), call, outer);
    if (is_ewi) head[nh++] = ph_lvar(c, nt, 1, pn[1], ph_lvar(c, nt, 0, in, -1, call, outer), call, outer);
  } else if (kind == 2 || kind == 4) {
    head[nh++] = ph_lvar(c, nt, 1, pn[0], cur, call, outer);
  } else {
    /* (the keys as they were when the walk began, each one passed by once the Hash has dropped it -- a delete or a
       compact! while the fiber was parked -- as CRuby's cursor passes it by; its value read at its turn) */
    head[nh++] = ph_lvar(c, nt, 1, pn[0], pi_call(c, nt, ph_lvar(c, nt, 0, kn, -1, call, outer), "[]", cur, call), call, outer);
    head[nh++] = ph_lvar(c, nt, 1, in, pi_call(c, nt, ph_lvar(c, nt, 0, in, -1, call, outer), "+", pi_int(c, nt, 1, call), call), call, outer);
    int base = nt->count, nx = nt_new_node(nt, "NextNode");
    if (nx < 0) return 0;
    comp_stamp_nodes_from(c, base, call);
    nt_node_set_int(nt, nx, "node_line", nt_int(nt, call, "node_line", 0));
    nt_node_set_int(nt, nx, "node_file", nt_int(nt, call, "node_file", 0));
    head[nh++] = ph_guard(c, nt, 1, pi_call(c, nt, ph_lvar(c, nt, 0, an, -1, call, outer), "key?", ph_lvar(c, nt, 0, pn[0], -1, call, outer), call), nx, call);
    head[nh++] = ph_lvar(c, nt, 1, pn[1], pi_call(c, nt, ph_lvar(c, nt, 0, an, -1, call, outer), "[]", ph_lvar(c, nt, 0, pn[0], -1, call, outer), call), call, outer);
  }
  if (kind != 3) head[nh++] = ph_lvar(c, nt, 1, in, pi_call(c, nt, ph_lvar(c, nt, 0, in, -1, call, outer), "+", pi_int(c, nt, 1, call), call), call, outer);
  nh += pi_resets(c, nt, blk, pn, npn, call, outer, head + nh, 24 - nh);
  for (int k = 0; k < nh; k++) if (head[k] < 0) return 0;
  for (int k = 0; k < np; k++) if (pre[k] < 0) return 0;
  if (cond < 0) return 0;
  /* the body: the head, the block's statements, and for map / select its value collected */
  int bc2 = 0; const int *bb = nt_arr(nt, body, "body", &bc2);
  int nbody = nh + bc2 + 2;
  int *lb = sp_xmalloc(sizeof(int) * (size_t)nbody), nlb = 0;
  for (int k = 0; k < nh; k++) lb[nlb++] = head[k];
  bb = nt_arr(nt, body, "body", &bc2);
  for (int k = 0; k < bc2 - ((is_map || is_sel) ? 1 : 0); k++) lb[nlb++] = bb[k];
  if (is_map || is_sel) {
    int last = bb[bc2 - 1];
    if (is_map) lb[nlb++] = pi_call(c, nt, ph_lvar(c, nt, 0, rn, -1, call, outer), "<<", last, call);
    else {
      int push = pi_call(c, nt, ph_lvar(c, nt, 0, rn, -1, call, outer), "<<", ph_lvar(c, nt, 0, pn[0], -1, call, outer), call);
      lb[nlb++] = push >= 0 ? ph_guard(c, nt, 0, last, push, call) : -1;
    }
    if (lb[nlb - 1] < 0) { free(lb); return 0; }
  }
  int base = nt->count;
  int lbody = ast_stmts(nt, lb, nlb), wl = nt_new_node(nt, "WhileNode");
  free(lb);
  if (lbody < 0 || wl < 0) return 0;
  comp_stamp_nodes_from(c, base, call);
  nt_node_set_ref(nt, wl, "predicate", cond);
  nt_node_set_ref(nt, wl, "statements", lbody);
  nt_node_set_int(nt, wl, "node_line", nt_int(nt, call, "node_line", 0));
  nt_node_set_int(nt, wl, "node_file", nt_int(nt, call, "node_file", 0));
  for (int round = 0; round < 16; round++) if (!ph_stmts(c, nt, names, lbody, outer)) break;
  /* in the list: the temps, the loop, and the value where it is used or written */
  SP_VEC_ENSURE(*nb, *cnb, *nnb + np + 2, 16);
  for (int k = 0; k < np; k++) (*nb)[(*nnb)++] = pre[k];
  (*nb)[(*nnb)++] = wl;
  int val = (is_map || is_sel) ? ph_lvar(c, nt, 0, rn, -1, call, outer)
          : kind == 4 ? -1 : ph_lvar(c, nt, 0, an, -1, call, outer);
  if (wr >= 0) {
    if (val < 0) return 0;
    nt_node_set_ref(nt, wr, "value", val);
    (*nb)[(*nnb)++] = wr;
  } else if (used && val >= 0) (*nb)[(*nnb)++] = val;
  (void)st; (void)i; (void)s;
  return 1;
}
/* may code n park, on the settled types: a Fiber.yield, a yield where yields may, or a call of a name that may whose
   receiver is the program's object (or not known) -- a builtin's (an Array's <<) does not */
/* (g_pi_seen: the methods a pi_parks query has gone into) */
static int pi_parks(Compiler *c, const NodeTable *nt, ANameHash *names, int n, int depth) {
  if (n < 0 || depth > 400) return 0;
  NodeKind k = nt_kind(nt, n);
  if (k == NK_DefNode) return 0;
  if (k == NK_YieldNode && anh_has(names, "__yield__")) return 1;
  if (k == NK_CallNode) {
    const char *nm = nt_str(nt, n, "name");
    if (pk_is_fiber_yield(nt, n)) return 1;
    if (nm && anh_has(names, nm)) {
      int recv = nt_ref(nt, n, "receiver");
      if (recv < 0 || nt_kind(nt, recv) == NK_SelfNode) return 1;
      /* (a receiver of no known class does not count: a missed block keeps its literal and its fiber a stack, where a
         wrong one could reach a method the C cannot hand a Proc) */
      TyKind rt = infer_type(c, recv);
      if (rt == TY_PROC) return 1;
      if (ty_is_object(rt)) {
        /* (the method the receiver's class runs: its own body may park, an attribute's cannot) */
        int mi = call_target(c, n, ty_object_class(rt), nm, 0, NULL);
        if (mi < 0) return 1;
        const Scope *m = &c->scopes[mi];
        int body = m->def_node >= 0 ? nt_ref(nt, m->def_node, "body") : -1;
        /* (its body by the same test, each method once a query) */
        if (body >= 0 && mi < (int)(sizeof g_pi_seen) * 8 && !(g_pi_seen[mi >> 3] & (1u << (mi & 7)))) {
          g_pi_seen[mi >> 3] |= (unsigned char)(1u << (mi & 7));
          if (pi_parks(c, nt, names, body, depth + 1)) return 1;
        }
        else if (body >= 0 && mi >= (int)(sizeof g_pi_seen) * 8 && ph_reaches(nt, body, names, 0)) return 1;
      }
    }
  }
  int ch;
  for (NtChildIter it = nt_children(nt, n); nt_child_next(nt, &it, &ch); ) if (pi_parks(c, nt, names, ch, depth + 1)) return 1;
  return 0;
}
/* desugar_park_iters' walks: 0 marks the calls a block that may park is handed to (park_pf, for the clones), 1 makes
   their blocks once ahead of them where the target's clone came, and unmarks the others */
static int g_pi_mode = 1;
int make_yield_proc_forms(Compiler *c);   /* (analyze.c) */
static int pi_yield_in_block(const NodeTable *nt, int n, int in_blk, int depth) {
  if (n < 0 || depth > 400) return 0;
  NodeKind k = nt_kind(nt, n);
  if (k == NK_DefNode) return 0;
  if (k == NK_YieldNode && in_blk) return 1;
  int inner = in_blk || k == NK_BlockNode || k == NK_LambdaNode;
  int ch;
  for (NtChildIter it = nt_children(nt, n); nt_child_next(nt, &it, &ch); ) if (pi_yield_in_block(nt, ch, inner, depth + 1)) return 1;
  return 0;
}
/* a yield under n, outside the defs it holds (a block's yield is its method's) */
static int pi_has_yield(const NodeTable *nt, int n, int depth) {
  if (n < 0 || depth > 400) return 0;
  NodeKind k = nt_kind(nt, n);
  if (k == NK_YieldNode) return 1;
  if (k == NK_DefNode) return 0;
  int ch;
  for (NtChildIter it = nt_children(nt, n); nt_child_next(nt, &it, &ch); ) if (pi_has_yield(nt, ch, depth + 1)) return 1;
  return 0;
}
static int pi_block_target_ok(Compiler *c, NodeTable *nt, ANameHash *names, int call) {
  if (nt_kind(nt, call) != NK_CallNode || nt_int(nt, call, "node_bi", 0) || nt_int(nt, call, "park_pf", 0) == 1) return 0;
  int bk = nt_ref(nt, call, "block");
  if (bk < 0 || nt_kind(nt, bk) != NK_BlockNode) return 0;
  /* (a block that yields its method's own block stays a literal: a Proc may not yield) */
  if (pi_has_yield(nt, nt_ref(nt, bk, "body"), 0)) return 0;
  memset(g_pi_seen, 0, sizeof g_pi_seen);
  if (!pi_parks(c, nt, names, nt_ref(nt, bk, "body"), 0)) return 0;
  const char *nm = nt_str(nt, call, "name");
  if (!nm || sp_streq(nm, "proc") || sp_streq(nm, "lambda") || sp_streq(nm, "loop") || sp_streq(nm, "new")) return 0;
  int recv = nt_ref(nt, call, "receiver"), cls;
  if (recv < 0 || nt_kind(nt, recv) == NK_SelfNode) cls = comp_scope_of(c, call)->class_id;
  else {
    TyKind rt = infer_type(c, recv);
    if (!ty_is_object(rt)) return 0;
    cls = ty_object_class(rt);
  }
  int mi = call_target(c, call, cls, nm, 0, NULL);
  if (mi < 0 && (recv < 0 || nt_kind(nt, recv) == NK_SelfNode)) mi = call_target(c, call, -1, nm, CT_TOP, NULL);   /* (a top-level method's) */
  if (mi < 0 || mi >= c->nscopes) return 0;
  const Scope *m = &c->scopes[mi];
  if (m->def_node < 0 || nt_int(nt, m->def_node, "node_bi", 0)) return 0;
  if (!(m->yields || (m->blk_param && m->blk_param[0]))) return 0;
  /* (a method that only hands its block to fiber bodies of its own does not run it during the call: no park unwinds
     through it, and its literal is made on the caller's stack, proc_lit_on_stack) */
  if (m->yblk_fiber_only || ((m->yields || m->blk_param) && yblk_only_in_fibers(c, m))) return 0;
  /* (a yielding method runs a given Proc by its proc-form clone: the pass's second walk takes a call only where the
     clone came -- a splice of a block-driving one takes no Proc) */
  if (g_pi_mode == 1 && m->yields && comp_scope_pf_clone(c, m) < 0) return 0;
  /* (nor one that yields from a block of its own, `rel.each { |r| yield r }`: its clone is settled as one no call runs
     (pf_settle_blk_cell_clones), and the call would have no function to go to) */
  if (m->yields && pi_yield_in_block(nt, m->body, 0, 0)) return 0;
  return 1;
}
static int pi_stmts(Compiler *c, NodeTable *nt, ANameHash *names, int st, int outer) {
  int bc = 0;
  nt_arr(nt, st, "body", &bc);
  if (bc <= 0) return 0;
  int lp0 = comp_parent_map(c)[st];
  int in_loop = lp0 >= 0 && (nt_kind(nt, lp0) == NK_WhileNode || nt_kind(nt, lp0) == NK_UntilNode);
  int changed = 0, *nb = NULL, nnb = 0, cnb = 0;
  for (int i = 0; i < bc; i++) {
    int s = nt_arr(nt, st, "body", &bc)[i];
    int used = !(i + 1 < bc || in_loop);
    NodeKind sk = nt_kind(nt, s);
    int call = -1, wr = -1;
    if (sk == NK_CallNode) call = s;
    else if (sk == NK_LocalVariableWriteNode && nt_int(nt, s, "depth", 0) == 0 && nt_kind(nt, nt_ref(nt, s, "value")) == NK_CallNode) { call = nt_ref(nt, s, "value"); wr = s; }
    if (call >= 0 && g_pi_mode == 1 && pi_rewrite(c, nt, names, st, i, s, call, wr, used, outer, &nb, &nnb, &cnb)) { changed++; continue; }
    /* a call of a program method that runs its block, the block one that may park: the block made once ahead of
       it (`t = proc { ... }; m(&t)`), the call running m's proc-form clone (park_pf); on the settled types, so the
       method is the program's own (a builtin's, or a name only a builtin defines, keeps its literal) */
    if (call < 0 && sk == NK_ReturnNode) {
      int ra = nt_ref(nt, s, "arguments"), rc = 0;
      const int *rv = ra >= 0 ? nt_arr(nt, ra, "arguments", &rc) : NULL;
      if (rc == 1 && nt_kind(nt, rv[0]) == NK_CallNode) call = rv[0];
    }
    if (call >= 0 && g_pi_mode == 0 && nt_kind(nt, call) == NK_CallNode && pi_block_target_ok(c, nt, names, call)) {
      nt_node_set_int(nt, call, "park_pf", 2);   /* (a candidate: the clones are made for its name) */
      SP_VEC_ENSURE(nb, cnb, nnb + 1, 16);
      nb[nnb++] = s;
      continue;
    }
    if (call >= 0 && g_pi_mode == 1 && nt_kind(nt, call) == NK_CallNode && nt_int(nt, call, "park_pf", 0) == 2) {
      nt_node_set_int(nt, call, "park_pf", 0);
      if (!pi_block_target_ok(c, nt, names, call)) { SP_VEC_ENSURE(nb, cnb, nnb + 1, 16); nb[nnb++] = s; continue; }
      int w = ph_block_out(c, nt, call, outer);
      if (w >= 0) {
        SP_VEC_ENSURE(nb, cnb, nnb + 2, 16);
        nb[nnb++] = w; nb[nnb++] = s;
        changed++;
        continue;
      }
    }
    SP_VEC_ENSURE(nb, cnb, nnb + 1, 16);
    nb[nnb++] = s;
  }
  if (changed) nt_node_set_arr(nt, st, "body", nb, nnb);
  free(nb);
  return changed;
}
static int pi_walk(Compiler *c, NodeTable *nt, ANameHash *names, int n, int outer, int depth) {
  if (n < 0 || depth > 2000) return 0;
  NodeKind k = nt_kind(nt, n);
  if (k == NK_ClassNode || k == NK_ModuleNode || k == NK_SingletonClassNode || k == NK_ProgramNode ||
      k == NK_DefNode || k == NK_BlockNode || k == NK_LambdaNode) outer = n;
  int changed = 0, ch, kids[64], nk = 0;
  for (NtChildIter it = nt_children(nt, n); nt_child_next(nt, &it, &ch); ) {
    if (nk < 64) kids[nk++] = ch;
    else changed += pi_walk(c, nt, names, ch, outer, depth + 1);
  }
  for (int i = 0; i < nk; i++) changed += pi_walk(c, nt, names, kids[i], outer, depth + 1);
  if (k == NK_StatementsNode) changed += pi_stmts(c, nt, names, n, outer);
  return changed;
}
int desugar_park_iters(Compiler *c) {
  if (!g_stackless_fibers) return 0;
  NodeTable *nt = (NodeTable *)c->nt;
  ANameHash names; memset(&names, 0, sizeof names);
  ph_park_names(nt, &names);
  /* (the helpers it shares with desugar_park_hoist read the names there too: ph_branch_write) */
  ANameHash *sv_names = ph_names_cur;
  ph_names_cur = &names;
  int changed = 0, np = 0;
  const int *pv = nt_nodes_of_kind(nt, NK_ProgramNode, &np);
  int *progs = sp_xmalloc(sizeof(int) * (size_t)(np > 0 ? np : 1)); memcpy(progs, pv, sizeof(int) * (size_t)np);
  /* (the calls a parking block is handed to, marked; their methods' clones made; then the rewrites) */
  g_pi_mode = 0;
  for (int i = 0; i < np; i++) pi_walk(c, nt, &names, progs[i], -1, 0);
  make_yield_proc_forms(c);
  g_pi_mode = 1;
  for (int i = 0; i < np; i++) changed += pi_walk(c, nt, &names, progs[i], -1, 0);
  /* (a candidate the rewrite did not reach -- under a statement mode 1 rewrote first -- keeps its literal block) */
  NT_FOREACH_KIND(nt, NK_CallNode, k2) if (nt_int(nt, k2, "park_pf", 0) == 2) nt_node_set_int(nt, k2, "park_pf", 0);
  free(progs);
  ph_names_cur = sv_names;
  anh_free(&names);
  return changed;
}
