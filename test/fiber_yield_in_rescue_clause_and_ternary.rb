# A park in a rescue clause (moved past its begin, behind the exception it took), in a ternary's branch, in an
# elsif, and in an Array literal's element: each a statement's call, the same values as CRuby.
class Oops < StandardError; end
def wait_once(t) = Fiber.yield(t)
def work(i)
  raise Oops, "bad #{i}" if i.odd?
  i * 2
end
def step(i)
  out = nil
  begin
    out = work(i)
  rescue Oops => e
    wait_once([:in_rescue, e.message])
    out = -i
  rescue ArgumentError
    wait_once(:arg)
    out = 0
  end
  wait_once([:after, out])
  out
end
f1 = Fiber.new { [step(1), step(2), step(3)] }
r = []
x = f1.resume
while f1.alive?
  r << x
  x = f1.resume
end
p r, x
def take(x)
  Fiber.yield
  x * 10
end
def pick(c, a)
  v = c ? take(a) : a + 1
  w = if c then a elsif a > 5 then take(a + 1) else take(a + 2) end
  [v, w]
end
f2 = Fiber.new { r = []; r << pick(true, 1); r << pick(false, 7); r << pick(false, 2); r }
y = f2.resume
y = f2.resume while f2.alive? && !y.is_a?(Array)
p y
