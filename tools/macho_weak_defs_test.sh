#!/bin/sh
# A macOS executable with a weak definition, or one that binds to weak
# symbols, has dyld coalesce weak symbols across every loaded image before
# the program's first instruction (lib/sp_alloc.c: about 0.45M instructions
# a start). An ordinary program carries neither flag. Run from the Spinel
# root; on other systems it passes without checking.
set -eu
[ "$(uname -s)" = Darwin ] || { echo "macho-weak-defs-test: skipped (not macOS)"; exit 0; }
SPINEL=${SPINEL:-bin/spinel}
mkdir -p build
tmp=$(mktemp -d build/macho-weak-defs.XXXXXX)
trap 'rm -rf "$tmp"' EXIT HUP INT TERM
cat > "$tmp/t.rb" <<'RB'
words = %w[a bb ccc]
h = words.to_h { |w| [w, w.size] }
GC.start
puts h.values.sum
RB
"$SPINEL" "$tmp/t.rb" -o "$tmp/t" > "$tmp/log" 2>&1 || { tail -n 5 "$tmp/log" >&2; echo "macho-weak-defs-test: FAIL (did not compile)"; exit 1; }
[ "$("$tmp/t")" = 6 ] || { echo "macho-weak-defs-test: FAIL (wrong output)"; exit 1; }
flags=$(otool -hv "$tmp/t" | tail -n 1)
case "$flags" in
  *WEAK_DEFINES*|*BINDS_TO_WEAK*) echo "macho-weak-defs-test: FAIL (header flags:$flags)"; exit 1 ;;
esac
echo "macho-weak-defs-test: ok"
