# Two samples or permanent ambiguity

The [reversible rotor](SLIP_ROTOR.md) has N = 2n sites, n ≥ 2, and
period P = 2N+2 ticks. At a tick measure the sum of even displacements
minus the sum of odd displacements. Take a second measurement d ticks
later, with known d reduced modulo P. Each reading can have independent
adversarial error of magnitude at most ε ≥ 0.

[SlipDelay.threshold](SlipDelay.lean) proves that these readings uniquely
identify the initial phase for every allowed error exactly when

    d is neither 0 nor N+1 modulo P, and ε < (1 − 1/N)/2.

At equality two adjacent phases can produce the same measured pair.
This threshold uses a sum. For the contrast divided by N the admissible
error is smaller by a factor N. The result assumes known tick timing
and the specified rotor family.

## Why the interval matters

An equal scalar reading means the two phases are identical or reflected
about phase zero. Distinct reflected phases remain reflected after adding
d precisely when twice d vanishes modulo P. In these two cases, repeating
the sampling schedule forever cannot remove the ambiguity. The theorem
forever gives two initial phases with identical complete displacement
vectors at every sampled instant and different absolute errors one tick
after the start. Their sampled futures agree. The lost prediction is
about what happens between samples.

For every other interval some sample separates the two heights. Distinct
heights differ in contrast by at least 1 − 1/N. For sharpness, among the
two edges starting at phases 1 and 3 at least one stays away from both
turning points after shifting by d. On that edge both reading differences
are exactly 1 − 1/N. Midpoint errors therefore defeat unique decoding.

For N = 100 the period is 202. Sampling every 101 ticks can conceal the
direction forever. Two observations 100 ticks apart suffice for errors
strictly below 0.495 in summed contrast, even though 100 and 202 share
a factor. Visiting every phase is unnecessary for identification.

This is an exact observability calculation for a constructed folded
cycle. It neither derives the clock nor implies the same threshold for
general oscillator networks. The underlying state here is one phase.

Run atlas/check-slip-delay.sh and python3 -B -m unittest atlas/test_slip_rotor_delay.py.
The latter compares all phase pairs at every lag for 13 ring sizes using
exact displacements from the independent Python rotor model.
