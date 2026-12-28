# A park inside a literal block given to a method that yields to it (one the C would splice in): the call runs the
# method's proc-form clone, a frame a rewind re-enters, so the method's statements around its yield run once.
$log = []
def wrap(t)
  $log << [:before, t]
  v = yield(t)
  $log << [:after, t, v]
  v
end
def act
  a = wrap(1) { |x| Fiber.yield(x) + 10 }
  b = wrap(2) { |x| wrap(3) { |y| Fiber.yield(y) * 2 } + x }
  [a, b]
end
f = Fiber.new { act }
out = []
x = f.resume
k = 100
while f.alive?
  out << x
  x = f.resume(k)
  k += 1
end
p out, x, $log
