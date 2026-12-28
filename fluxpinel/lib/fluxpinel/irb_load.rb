# irb_load.rb -- loads IRB for a session (--irb, --irb-port), or says what
# the build needs.
#
# Fluxpinel runs the irb of the build (IRB_LIBS, tools/gem_dirs.rb; in a
# tree that moved, the copies in that tree's deps/libs), or the one that
# -I or RUBYLIB names. An irb before 1.18 parses with ripper, which
# Fluxpinel has over prism (lib/ripper.rb). irb 1.18 and later parse with
# prism, whose Ruby library must be the build's: its FFI backend is patched
# to call the prism linked in Fluxpinel (patches/prism_ffi.patch), and the
# prism gem of a Ruby installed on the machine looks for a libprism of its
# own.
#
# When IRB does not load -- a library missing, or a copy of the machine's
# Ruby that fails as it loads -- one line names the problem and the fix,
# and the process exits with status 1, with no backtrace.

begin
  require "irb"
rescue LoadError, StandardError => e
  why = e.message.to_s.lines.first.to_s.strip
  why = why[0, 157] + "..." if why.size > 160
  from = $LOAD_PATH.find { |d| File.exist?(File.join(d.to_s, "irb.rb")) }
  host = from ? " (irb from #{from})" : ""
  warn "fluxpinel: IRB does not load#{host}: #{why} -- it needs the irb (1.18 or later), reline, " \
       "prism and rdoc of this build: run `make libs` and `make` in Fluxpinel's directory, " \
       "reinstall the archive it came in, or name the libraries with -I or RUBYLIB."
  exit 1
end
