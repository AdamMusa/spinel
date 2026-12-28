# A park in an interpolation, in && / || / ||= / &&=, in a begin used as a value (its body and its rescue clause), and
# in an ensure clause (on the way out normally and with an exception, which goes on after it): CRuby's values.
class Bad < StandardError; end
$log = []
def take(x)
  Fiber.yield(x)
  x
end
def interp(i) = "v=#{take(i)}!"
def orr(i)
  a = nil
  a = (i > 5 ? i : nil) || take(i + 100)
  b = i
  b &&= take(b * 2)
  c = nil
  c ||= take(7)
  i.odd? || take(-1)
  [a, b, c]
end
def bval(i)
  v = begin
    raise Bad, "no" if i.odd?
    take(i)
  rescue Bad => e
    take(e.message.size)
  end
  v
end
def ens(i)
  begin
    raise Bad, "boom" if i == 3
    $log << [:body, i]
  ensure
    take(:ens)
    $log << [:ensure, i]
  end
  $log << [:after, i]
  i
end
def run(f)
  out = []
  x = f.resume
  while f.alive?
    out << x
    x = f.resume
  end
  [out, x]
end
p run(Fiber.new { [interp(4), orr(1), orr(8), bval(2), bval(3), ens(1)] })
begin
  p run(Fiber.new { ens(3) })
rescue Bad => e
  p [:raised, e.message]
end
p $log
