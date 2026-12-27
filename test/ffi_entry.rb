# spinel: not-cruby -- uses Spinel-only ffi_source, ffi_func and ffi_entry
# ffi_entry exports a module method to the program's own C as
# sp_entry_<Module path>_<name>, declared ahead of the ffi_source fragments.
# The C below calls four of them: an Integer in and out, a String in and out
# (the method gets a copy of the bytes, NULL is nil), a Float out, and one
# with no result. On Linux it calls them on a stack it mapped itself, as a
# coroutine scheduler does; elsewhere directly. The output is the same.
module Outer
  module Sched
    ffi_source <<~'C'
      #include <string.h>
      #include <stdlib.h>
      #if defined(__linux__)
      #include <ucontext.h>
      #include <sys/mman.h>
      static ucontext_t sp_fe_main, sp_fe_co;
      static long sp_fe_arg, sp_fe_ret;
      static void sp_fe_body(void) {
        long t = 0;
        for (long i = 1; i <= sp_fe_arg; i++) t += sp_entry_Outer_Sched_step(i);
        sp_fe_ret = t;
      }
      static long sp_fe_on_stack(long n) {
        size_t sz = 256 * 1024;
        void *st = mmap(NULL, sz, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        if (st == MAP_FAILED) abort();
        getcontext(&sp_fe_co);
        sp_fe_co.uc_stack.ss_sp = st;
        sp_fe_co.uc_stack.ss_size = sz;
        sp_fe_co.uc_link = &sp_fe_main;
        sp_fe_arg = n;
        makecontext(&sp_fe_co, sp_fe_body, 0);
        swapcontext(&sp_fe_main, &sp_fe_co);
        munmap(st, sz);
        return sp_fe_ret;
      }
      #else
      static long sp_fe_on_stack(long n) {
        long t = 0;
        for (long i = 1; i <= n; i++) t += sp_entry_Outer_Sched_step(i);
        return t;
      }
      #endif
      long sp_fe_run(long n) {
        long total = sp_fe_on_stack(n);
        const char *g = sp_entry_Outer_Sched_greet("matz");
        const char *z = sp_entry_Outer_Sched_greet(NULL);
        double h = sp_entry_Outer_Sched_half(7);
        sp_entry_Outer_Sched_note(total);
        return total * 1000 + (long)strlen(g) * 10 + (z ? 0 : 1) + (long)(h * 100000);
      }
    C
    ffi_entry :step, [:long], :long
    ffi_entry :greet, [:str], :str
    ffi_entry :half, [:long], :double
    ffi_entry :note, [:long], :void
    ffi_func :sp_fe_run, [:long], :long

    @seen = []
    @kept = nil
    def self.step(i)
      @seen << i
      i * 10
    end
    def self.greet(name)
      return nil if name.nil?
      s = "hello, " + name
      name << "!"            # the copy is the method's own
      @kept = s              # kept alive while C reads the bytes
      s
    end
    def self.half(n) = n / 2.0
    def self.note(total)
      puts "note #{total}: #{@seen.inspect}"
    end
  end
end
p Outer::Sched.sp_fe_run(4)
