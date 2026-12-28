# A park inside a block passed to a method that runs it (yield, &blk.call, an around chain): the block is made once
# ahead of the call, so what it writes reaches the caller after the fiber resumes; CRuby's values.
class Ctl
  def initialize; @log = []; end
  attr_reader :log
  def around(tag, &blk)
    @log << [:before, tag]
    r = wrap { blk.call }
    @log << [:after, tag]
    r
  end
  def wrap
    v = yield
    [:wrapped, v]
  end
  def twice
    a = yield(1)
    b = yield(2)
    a + b
  end
  def act(i)
    got = nil
    count = 0
    res = around(i) do
      got = Fiber.yield([:park, i])
      count += 1
      got.to_s * 2
    end
    sum = twice { |n| Fiber.yield([:n, n]) + count }
    [res, got, count, sum]
  end
end
c = Ctl.new
f = Fiber.new { [c.act(1), c.act(2)] }
out = []
x = f.resume
k = 0
while f.alive?
  out << x
  k += 1
  x = f.resume(k)
end
p out, x, c.log
