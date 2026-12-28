class Ch
  def initialize(n) = (@n = n)
  def n = @n
end
class Other
  def n = -1
end
$mixed = []
$mixed << Ch.new(1)
$mixed << Other.new
p $mixed.map(&:n)
$ints = []
3.times { |i| $ints << i * 2 }
p $ints.sum
$objs = []
4.times { |i| $objs << Ch.new(i) }
p $objs.map(&:n), $objs[2].n, $objs.size
def add_more = ($objs << Ch.new(9))
add_more
p $objs.last.n
$objs = $objs.reverse
p $objs.first.n
$chans = []
3.times { |i| $chans << Ch.new(i + 10) }
x = $chans[1]
p x.n
$maybe = []
$maybe ||= [Ch.new(0)]
p $maybe.size
