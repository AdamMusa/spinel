#!/bin/sh
# N classes whose initialize takes ten keywords that default to nil, as the
# parameter classes of a generated API client do, beside one default that
# calls its own method. Each default made a row and a column of the matrix the
# recursive-default pass searches for cycles, whose rows each search read
# whole: N^2 in the defaults, though one that calls nothing is in no cycle.
N=${1:-10}
awk -v N="$N" 'BEGIN {
  print "def depth(n, acc = (n > 0 ? depth(n - 1) + 1 : 0)) = acc"
  print "p depth(3)"
  for (i = 0; i < N; i++)
    printf "class P%d\n  attr_reader :k0\n  def initialize(k0: nil, k1: nil, k2: nil, k3: nil, k4: nil, k5: nil, k6: nil, k7: nil, k8: nil, k9: nil)\n    @k0 = k0\n  end\nend\np P%d.new(k0: %d).k0\n", i, i, i
}'
