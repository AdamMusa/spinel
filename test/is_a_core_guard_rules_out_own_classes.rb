# Under `x.is_a?(Integer)` (an if's then-arm, or after `return ... unless
# x.is_a?(Integer)`), a boxed x is an Integer: a class of the program whose
# own to_i answers something else is no candidate of `x.to_i` there, so the
# method's answer stays an Integer (the Makefile's infer-test compiles this
# with --warn-widen). A class under a core class (`Err < StandardError`) is
# still one under is_a?(StandardError), and a reopened Integer's method still
# answers.
class Bn
  def initialize(v) = @v = v
  def to_i = "bn:#{@v}"
  def half = :bn
end

CODES = { ok: 200, not_found: 404 }

def code_for(status)
  return status.to_i if status.is_a?(Integer)
  code = CODES[status]
  raise ArgumentError, "unknown status" if code.nil?
  code.to_i
end

def number_or_zero(x)
  return 0 unless x.is_a?(Integer)
  x.to_i + 1
end

def total(list)
  t = 0
  list.each { |x| t += code_for(x) + number_or_zero(x) }
  t
end

p Bn.new(7).to_i
p total([200, :not_found, :ok, 3])

class Err < StandardError
  def code = 7
end

class Other
  def code = "other"
end

def code_of(x) = x.is_a?(StandardError) ? x.code : 0
[Err.new, Other.new, 5].each { |x| p code_of(x) }
p Other.new.code

class Integer
  def half = self / 2
end

def halves(x) = x.is_a?(Integer) ? x.half : x.class.name
[10, Bn.new(1), 7].each { |x| p halves(x) }
