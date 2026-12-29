# A method whose block returns from it (a proc-return frame) parks: the park leaves its frame's home, and the
# resume arms a new one, which a return made after the park lands in.
def first_big(list)
  Fiber.yield :looking
  list.each { |x| return x if x > 10 }
  nil
end

def after_park(list, tag)
  found = nil
  list.each do |x|
    if x == 3
      v = Fiber.yield tag
      return "#{tag}:#{v}" if v == :stop
      found = v
    end
  end
  "#{tag}:done:#{found}"
end

def nested(list)
  r = after_park(list, :inner)
  list.each { |x| return "early #{r}" if x > 100 }
  "nested #{r}"
end

f = Fiber.new { first_big([1, 20, 3]) }
p f.resume, f.resume

g = Fiber.new { after_park([1, 2, 3, 4], :g) }
p g.resume, g.resume(:stop)

h = Fiber.new { after_park([3, 4], :h) }
p h.resume, h.resume(:go)

k = Fiber.new { nested([1, 3, 200]) }
p k.resume
GC.start
p k.resume(:stop)

m = Fiber.new { [nested([3]), nested([3, 500])] }
p m.resume, m.resume(:x), m.resume(:y)
