# A method whose block (yielded, or &blk called) is only run by a Fiber.new body it makes: the block parks there and
# runs later, its fibers each holding the Proc (no cell of the method's).
FIBERS = []
def spawn
  FIBERS << Fiber.new { yield }
  nil
end
def spawn2(&blk)
  FIBERS << Fiber.new { blk.call }
  nil
end
out = []
i = 0
while i < 3
  k = i
  spawn { Fiber.yield; out << [:y, k] }
  spawn2 { Fiber.yield; out << [:c, k] }
  i += 1
end
FIBERS.each { |f| f.resume }
GC.start
FIBERS.each { |f| f.resume }
p out
p FIBERS.map(&:alive?)
