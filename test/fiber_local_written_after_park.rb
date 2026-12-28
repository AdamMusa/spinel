# Locals written after a park before any read need no restoring; ones read later do.
JOBS = ["a", "b", "c"]
def wait_for(ms, i)
  r = ms * 2
  tag = "t#{i}"
  if r > 0
    Fiber.yield(i)
    r = ms + 1
  end
  if r == ms + 1
    job = JOBS[i % 3]
    GC.start
    return "#{tag}:none" if job.nil?
    return "#{tag}:#{job}#{ms}"
  end
  k = 0
  while k < 2
    v = Fiber.yield(:loop)
    k += 1
    last = v
  end
  "#{tag}:#{last}"
end
fs = (0..3).map { |i| Fiber.new { wait_for(i == 0 ? 0 : i * 10, i) } }
fs.each { |f| p f.resume }
fs.each_with_index { |f, i| p f.resume(i) }
p fs[0].resume(:last)
