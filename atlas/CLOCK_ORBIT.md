# A clock shift that works at every finite depth and fails globally

Start every oscillator at phase 1. In a second bank start every oscillator
one third of a turn ahead. Mode j makes one turn in 2·4ʲ scaled time units.
A shift of 2·4ᴺ/3 aligns modes 0 through N exactly, because every power
of four leaves remainder one on division by three. The next mode advances
only one twelfth of a turn. Increasing N pushes the discrepancy towards
slower and weaker modes.

**No real time shift aligns the two banks.** For every fixed shift, the
fractional turn of sufficiently slow modes tends to zero. In the second
bank it stays at one third.

## What an observer can distinguish

Use the same real scalar sensor as [Finite bits](FINITE_BITS.md), with
weights 2⁻ʲ and zero bias. Let Y₀ be the reference trace and Yq the trace
with initial unit phases q. [ClockOrbit.lean](ClockOrbit.lean) proves two
criteria for this model.

| Requirement | Necessary and sufficient condition |
|---|---|
| Every finite prefix aligns exactly with its own shift | qⱼ = qⱼ₊₁⁴ for every j |
| For every tolerance, one shift approximates the **entire** trace uniformly over all real times | The same fourth-power condition |
| One shift aligns all modes exactly, equivalently Y₀(s+t) = Yq(t) for every t | The fourth-power condition and qⱼ → 1 |

The first two rows describe the inverse limit of circles under the fourth
power map, a solenoid. The last row describes the actual time orbit.
Its closure contains configurations that no finite elapsed time reaches.
The distinction is about the order of the quantifiers. A different origin
may be chosen at each precision. One origin must serve every observation
at that precision.

## Proof map

* `finiteCriterion` aligns the slowest requested mode by its principal
  argument. Raising to the fourth power propagates agreement back down.
* `unwrap` and `exactCriterion` show that if the phases tend to 1, eventually
  the principal arguments are small enough that multiplying by four cannot
  wrap them. The implied clock shifts then stop changing.
* `uniformTrace` bounds the entire remaining signal difference by 4·2⁻ᴺ.
  Conversely, `closureCriterion` uses the real inversion estimate to pass
  uniform trace convergence back to every phase and its fourth-power relation.
* `traceCriterion` uses the exact doubling sensor theorem. `strictGap`
  witnesses the separation with the one-third-turn bank.

The unknown origin is unrestricted. With a calibrated origin the earlier
reconstruction results still apply. This example relies on exact frequency
ratios and summable weights. It makes no claim that time emerges this way
in nature. A next question is how a finite prior bound on the origin
changes the best achievable trace agreement.

Run `sh atlas/check-clock-orbit.sh` and `sh atlas/check-tests.sh -p test_clock_orbit.py`.
The controls use rational turns for large shifts and check a broken link.
