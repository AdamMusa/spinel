#!/bin/sh
# An ffi_entry does not make the program's FFI calls copy their String
# arguments, as an ffi_callback does: a callback may run Ruby inside a C call
# that holds a String's live buffer, an entry is called only where none is
# held (docs/FFI.md). The same :str call, from a program with an entry and
# from one with a callback, read off the generated C. Run from the Spinel root.
set -eu
SPINEL=${SPINEL:-bin/spinel}
mkdir -p build
tmp=$(mktemp -d build/ffi-entry.XXXXXX)
trap 'rm -rf "$tmp"' EXIT HUP INT TERM

prog() {   # $1: the declaration that differs
  cat <<RB
module K
  ffi_source <<~'C'
    #include <string.h>
    long k_len(const char *s) { return (long)strlen(s); }
    void k_take(long (*f)(long)) { (void)f; }
  C
  $1
  ffi_func :k_len, [:str], :long
  def self.tick(n) = n + 1
end
s = +"abc"
s << "def"
p K.k_len(s)
RB
}
gen() {
  prog "$2" > "$tmp/$1.rb"
  "$SPINEL" "$tmp/$1.rb" -c -o "$tmp/$1.c" > "$tmp/$1.log" 2>&1 || { tail -n 5 "$tmp/$1.log" >&2; echo "ffi-entry-test: FAIL ($1 did not compile)"; exit 1; }
}
gen entry 'ffi_entry :tick, [:long], :long'
gen callback 'ffi_callback :cb, [:long], :long
  ffi_func :k_take, [:cb], :void'
grep -q 'sp_entry_K_tick' "$tmp/entry.c" || { echo "ffi-entry-test: FAIL (no sp_entry_K_tick in the entry's C)"; exit 1; }
grep -q 'k_len(sp_strbuf_read(' "$tmp/entry.c" || { echo "ffi-entry-test: FAIL (with an ffi_entry the :str argument is copied)"; exit 1; }
if grep -q 'k_len(sp_strbuf_read(' "$tmp/callback.c"; then
  echo "ffi-entry-test: FAIL (with an ffi_callback the :str argument is not copied: the check reads the wrong thing)"; exit 1
fi
echo "ffi-entry-test: ok"
