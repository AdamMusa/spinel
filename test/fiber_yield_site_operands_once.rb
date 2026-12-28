# A call that may reach Fiber.yield, whose receiver and arguments are calls of their own: each runs once, before the
# call, however often the call parks and resumes (and a collection while it is parked keeps what they answered).
$calls = 0
$q = []
class Box
  def initialize(v); @v = v; end
  def v = @v
  def take(label)
    Fiber.yield while $q.empty?
    "#{label}:#{@v + $q.shift}"
  end
end
def next_id
  $calls += 1
  Box.new($calls * 10)
end
def take(box, label)
  Fiber.yield while $q.empty?
  "#{label}:#{box.v + $q.shift}"
end
def chan_for(i) = (i.even? ? :even : :odd)
def wait_and_report(x)
  r = take(next_id, "w#{x}")
  return take(next_id, r)
end
f = Fiber.new do
  out = []
  a = take(next_id, chan_for(1).to_s)
  b = take(next_id, "b#{$calls}")
  out << a << b
  out << next_id.take("recv")
  out << wait_and_report(7)
  out
end
f.resume
$q << 1
f.resume
GC.start
4.times do |i|
  $q << i + 2
  r = f.resume
  p r if r.is_a?(Array)
end
p $calls
