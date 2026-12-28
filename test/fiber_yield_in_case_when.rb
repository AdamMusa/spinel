# A park in a case's arm (with a subject: Integer, Float, Regexp, Range tests; without one), as a statement and
# as a written value: an if/elsif chain of the same tests, CRuby's values.
def take(x)
  Fiber.yield(x)
  x
end
def kind(v)
  k = case v
      when Integer, Float then take(:num)
      when /a/ then take(:re)
      when 1..3 then :never
      else take(:other)
      end
  case
  when v.is_a?(String) && v.size > 3 then take(:long)
  when v == 9 then take(:nine)
  end
  case v
  when :sym then take(:s)
  end
  k
end
f = Fiber.new { [kind(5), kind("abc"), kind("long string"), kind(9), kind(:sym), kind(2.5)] }
ys = []
x = f.resume
while f.alive?
  ys << x
  x = f.resume
end
p ys, x
