module Co
  FIBERS = []
  def self.spawn(h)
    fibers = FIBERS
    fibers << nil while fibers.size <= h
    fibers[h] = Fiber.new do
      v = Fiber.yield(h)
      puts "fiber #{h} got #{v}"
    end
    fibers[h].resume
  end
  def self.wake(h, v)
    f = FIBERS[h]
    return if f.nil?
    FIBERS[h] = nil
    f.resume(v)
  end
end
Co.spawn(2); Co.spawn(0); Co.spawn(5)
p Co::FIBERS.count(&:nil?), Co::FIBERS.size
Co.wake(5, :five); Co.wake(0, :zero); Co.wake(3, :none)
p Co::FIBERS.map { |f| f.nil? ? 0 : 1 }
class Box
  ITEMS = []
  def self.add(x) = (ITEMS << x)
end
Box.add(Box.new); Box.add(Box.new)
p Box::ITEMS.size, Box::ITEMS.first.class
