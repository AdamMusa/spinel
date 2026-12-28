# An exception out of a fiber body after it has parked reaches the resumer's rescue, and the fiber is dead there;
# through two resumes, a rescue in the outer fiber's body takes the inner fiber's exception and keeps the outer
# fiber running, and one outside both ends both.
def wait_once(tag)
  Fiber.yield(tag)
end

inner = Fiber.new do
  wait_once(:inner_parked)
  raise ArgumentError, "inner failed"
end
p inner.resume
begin
  inner.resume
rescue ArgumentError => e
  p [:caught, e.message, inner.alive?]
end
begin
  inner.resume
rescue FiberError => e
  p [:dead, e.message]
end

outer = Fiber.new do
  i2 = Fiber.new do
    wait_once(:i2_parked)
    raise "i2 failed"
  end
  wait_once(i2.resume)
  begin
    i2.resume
  rescue => e
    wait_once([:outer_caught, e.message])
  end
  :outer_done
end
p outer.resume
p outer.resume
p outer.resume
p outer.alive?

deep = Fiber.new do
  d2 = Fiber.new do
    wait_once(:d2_parked)
    raise IndexError, "d2 failed"
  end
  d2.resume
  wait_once(:deep_parked)
  d2.resume
  :never
end
p deep.resume
begin
  deep.resume
rescue IndexError => e
  p [:outside, e.message, deep.alive?]
end
p Fiber.current.alive?
f3 = Fiber.new { wait_once(1); wait_once(2); 3 }
p [f3.resume, f3.resume, f3.resume]
