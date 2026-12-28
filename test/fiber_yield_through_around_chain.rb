# A park in a block an around-style method hands on through a block of its own (wrap { blk.call }): every method
# between the park and the block's caller keeps a record, so around's statements before and after it run once.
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
  def act(i)
    got = nil
    res = around(i) do
      got = Fiber.yield([:park, i])
      got.to_s
    end
    [res, got]
  end
end
c = Ctl.new
f = Fiber.new { c.act(1) }
out = []
x = f.resume
k = 0
while f.alive?
  out << x
  k += 1
  x = f.resume(k)
end
p out, x, c.log
