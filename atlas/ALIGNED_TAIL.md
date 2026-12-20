# Exact uniqueness and an infinite ambiguity at every positive tolerance

Fix a single scalar sensor and a single countable set of harmonic modes.

    Y(t) = Σⱼ 5⁻ʲ cⱼ sin(5⁻ʲ t),    j = 0,1,…,    −1 ≤ cⱼ ≤ 1.

The coefficient sequence can be read as initial displacements up to sign,
with zero initial velocities and the sensor summing velocities. This is a
convergent, continuous signal. It models the varying part of a response.
Summing a common unit initial velocity over infinitely many modes would
diverge. The frequency ladder and summable response are assumptions.

## Two ways to observe the same system

**Exact readings identify every real coefficient.** Sample at times
(2π/5)5ᵏ for k = 0,1,… . All faster modes vanish at the kth reading.
The target sine is at least 1/2 and the slower weights sum to one quarter
of the target weight. For two sequences with identical samples, a uniform
bound B on their coefficient differences therefore improves to B/2 at
every index. Iterating from B = 2 proves equality. This uses an infinite
sequence of exact values and unbounded waiting times.

**With uniform error ε, the entire tail beginning at N can share one
continuous record if and only if**

    ε ≥ (5/4)5⁻ᴺ.

Keep any first N coefficients fixed. Their signal alone works as the
common record at this tolerance. To prove necessity, use opposite signs
on any finite block from N through m, with zero coefficients beyond m.
At time (π/2)5ᵐ every sine in the block equals one because each power of
five is congruent to one modulo four. Half the gap between these records
approaches the geometric tail sum. The bound holds even if the observer
could choose an arbitrary common trace.

At ε = 0.001, fixing five coefficients suffices, since the tail radius is
0.0004. Fixing four leaves radius 0.002. This threshold concerns hiding
the whole tail at once. It does not certify recovery of the first five.
Errors may vary with the underlying history and time. Repeated independent
noise, additional sensors and active probes require separate analysis.

[Lean proof](AlignedTail.lean) · [Finite numerical checks](test_aligned_tail.py)
· [Finite grid comparison](RECALL_NOISE.md)

Run `sh atlas/check-aligned-tail.sh` and
`sh atlas/check-tests.sh -p test_aligned_tail.py`.
