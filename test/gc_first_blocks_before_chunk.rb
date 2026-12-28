# A size class's first blocks are malloc's until the class has asked for a
# chunk's worth; then it takes the slab. Objects of both kinds live side by
# side: a few kept in many classes, then one class pushed past a chunk's
# worth, with collections in between, and every object checked after.
class Box
  attr_reader :tag, :vals
  def initialize(tag, n)
    @tag = tag
    @vals = Array.new(n) { |i| i * 3 + tag.size }
  end
end

kept = []
1.upto(40) { |n| kept << Box.new("k#{n}", n) }
strs = (1..60).map { |n| "s" * n }
GC.start
many = Array.new(3000) { |i| Box.new("m#{i}", 2) }
GC.start
junk = Array.new(2000) { |i| [i, "j#{i}"] }
junk = nil
GC.start
ok = kept.each_with_index.all? { |b, i| b.tag == "k#{i + 1}" && b.vals.size == i + 1 && b.vals.last == i * 3 + b.tag.size }
p ok
p strs.map(&:size).sum
p many.count { |b| b.vals == [0 + b.tag.size, 3 + b.tag.size] }
p kept.map { |b| b.vals.sum }.sum
