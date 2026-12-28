# a local table of fibers
fs = []
3.times { |i| fs << Fiber.new { Fiber.yield(i); i * 10 } }
fs.each { |f| p f.resume }
p fs.map { |f| f.resume }
p fs.size, fs.first.alive?, fs.last.alive?
# nil slots, index stores, nil checks
gs = []
gs << nil while gs.size <= 4
gs[2] = Fiber.new { |x| Fiber.yield(x + 1); :done }
gs[4] = Fiber.new { :four }
p gs[2].resume(5), gs[4].resume
p gs.count(&:nil?), gs[0].nil?, gs[2].nil?, gs[9].nil?
gs[2] = nil
p gs.compact.size
# an instance table, a constant one, a global one
class Sched
  TAB = []
  def initialize = (@ready = [])
  def spawn(&blk)
    f = Fiber.new(&blk)
    @ready << f
    TAB << f
    $all << f
    f
  end
  def run
    while (f = @ready.shift)
      f.resume if f.alive?
    end
  end
  def size = @ready.size
end
$all = []
s = Sched.new
s.spawn { puts "a" }
s.spawn { puts "b" }
s.run
p s.size, Sched::TAB.size, $all.size, $all.all? { |f| !f.alive? }
h = { fibers: fs }
p h[:fibers].size
def takes(arr) = arr.size
p takes(fs)
p fs.inspect.start_with?("[#<Fiber")
