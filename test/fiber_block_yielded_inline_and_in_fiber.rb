$fibers = []
def spawn(on)
  if on
    f = Fiber.new do
      r = yield
      puts "fiber done #{r}"
    end
    $fibers << f
    f.resume
    return 1
  end
  r = yield
  puts "inline #{r}"
  0
end
count = 0
3.times do |i|
  spawn(i.odd?) do
    count += 1
    Fiber.yield if i.odd?
    s = "blk#{i}-#{count}"
    GC.start
    s
  end
end
p count
$fibers.each { |f| f.resume }
outer = Fiber.new do
  spawn(false) { v = Fiber.yield(:parked); "inline-parked #{v}" }
  :outer_done
end
p outer.resume
p outer.resume(42)
