# Exactly two fixed linear readings per circular phase

Take the [equal-action ramps](TIMING_CIRCLE.md). Let the first n phases
range independently over circles, with known nonzero amplitudes. Hold
every remaining phase fixed. Recovering the n phases for every possible
input requires exactly 2n real numbers from fixed real-linear measurements.

* **Sufficiency.** At the midpoint, the two coordinates of each pair
  determine its phase after subtraction of the known baseline and scaling.
* **Necessity.** With fewer readings, two inputs agree on every reading
  while differing by half a turn on at least one of the first n circles.
  This holds even for measurements mixing pairs and times. No decoder can
  distinguish identical data.

## Why the unit-length constraint saves no linear readings

A fixed linear sensor on the trajectories induces an affine map on the
2n real coordinates of the phase vectors. Differences remove the baseline.
Any nonzero vector in the kernel of its linear part can be scaled so the
largest complex coordinate has length one.

Every complex number of length at most one is half a chord of the unit
circle. Choose the two endpoints separately in each coordinate. Together
they form two allowed phase banks whose difference lies in the kernel.
A coordinate of length one forces a diameter, giving the half-turn error.

The argument uses the full product of circles. The result counts real
outputs, not devices or bits. It gives no lower bound for adaptive or
nonlinear measurements, nor for correlated phase sets. In the infinite
bank any fixed finite collection of linear readings misses some such pair
by taking n larger than half the number of readings.

[Lean](PhaseRank.lean) proves the chord construction, the kernel collision,
and the two trajectory bounds in `history` and `sufficient`. Run
`sh atlas/check-phase-rank.sh` and `python3 -B -m unittest atlas.test_phase_rank`.
