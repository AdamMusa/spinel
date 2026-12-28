# A park inside a builtin iterator's block -- Array#each / map / select, Integer#times, Hash#each, a Range's each --
# and in a local's compound assignment there: each a loop of the function's, CRuby's values.
def fetch(x)
  Fiber.yield(x)
  x * 2
end
def all_each(a)
  out = []
  a.each { |x| out << fetch(x) }
  out
end
def all_map(a) = a.map { |x| fetch(x) + 1 }
def all_times(n)
  s = 0
  n.times { |i| s += fetch(i) }
  s
end
def all_hash(h)
  r = []
  h.each { |k, v| r << [k, fetch(v)] }
  r
end
def all_range(n)
  t = 0
  (1...n + 1).each { |i| t += fetch(i) }
  t
end
def all_sel(a) = a.select { |x| fetch(x) > 4 }
f = Fiber.new { [all_each([1, 2]), all_map([3, 4]), all_times(3), all_hash({ a: 1, b: 2 }), all_range(2), all_sel([1, 2, 3])] }
ys = []
x = f.resume
while f.alive?
  ys << x
  x = f.resume
end
p ys, x
# a closure the block makes keeps its own element (the block stays a block: a loop would share one variable)
g = Fiber.new do
  procs = []
  3.times { |i| procs << -> { i * 10 }; fetch(i) }
  procs.map(&:call)
end
gs = []
y = g.resume
while g.alive?
  gs << y
  y = g.resume
end
p gs, y
