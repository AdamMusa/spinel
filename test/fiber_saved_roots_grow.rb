# A parked fiber's GC roots are saved at each switch away and marked while it
# waits. The saved array starts small (8 slots) and doubles as a fiber holds
# more, so these fibers hold a growing number of live objects across yields,
# with collections run while they are parked, and check every object after.
def hold(depth, acc)
  return Fiber.yield(acc.sum { |s| s.size }) if depth == 0
  s = "x" * (depth + 1)
  a = [s, depth.to_s]
  r = hold(depth - 1, acc << s)
  [r, a[0].size, a[1]].inspect.size + r.to_i
end

fibers = [1, 5, 20, 60].map do |n|
  Fiber.new { hold(n, []) }
end
firsts = fibers.map(&:resume)
p firsts
GC.start
junk = Array.new(2000) { |i| "junk#{i}" * 3 }
GC.start
p junk.size
lasts = fibers.map { |f| f.resume(nil) }
p lasts
p fibers.map(&:alive?)
