# How much error can hide a dedicated response?

At the [exact interaction cutoff](PRIVATE_FEATURES.md), put m = n − d ≥ 2.
The model contains m selected questions with all binary correction patterns
at levels 0 and L = 2γ. Approximate each squared correction by a sum of
nonnegative channel weights times nonnegative activations. Allow any number
of channels and uniform absolute error ε.

**If mε < L, every selected question has a distinct channel on which
its weight exceeds the combined weight of all other selected questions.**
For 499 questions the error must be below about 0.2004% of L. This
guarantees a majority of the weight within one channel. It says nothing
about what fraction of a question's total response that channel supplies.

## Why it works

Request the pattern where only question i needs correction. Its predicted
correction is at least L − ε. The other predictions together are at most
(m − 1)ε. If i never had a strict majority on any active channel, multiplying
by the nonnegative activations and summing would give the opposite inequality.
Two questions cannot both have a strict majority on the same channel.

[Lean](DominantChannels.lean) proves this implication, including selection
of the questions from the geometric model. Error applies to the factorisation.
The underlying geometric cutoff is exact.

## Why strict inequality matters

Here is a boundary construction for the selected cube alone. Normalise L to 1.
Use channels with weights e₀ + eⱼ and eⱼ for each j > 0. Question zero has
no strict majority anywhere. When zero is off, use the individual channels.
When zero and another question are on, use one corresponding pair and supply
the remaining active questions individually. Both cases are exact.

When only zero is on, activate every pair at 1/m. Zero receives (m − 1)/m
and each other question receives 1/m. The maximum error is exactly 1/m.
This is a sharp threshold for the cube with unrestricted channel count.
The construction does not impose minimum channel count or specify the
outside questions of a larger geometric model.

[Exact rational tests](test_dominance_edge.py) cover m from 2 through 8.
Run `sh atlas/check-dominant-channels.sh` and
`sh atlas/check-tests.sh -p test_dominance_edge.py`.

[Minimum channel count](ECONOMICAL_EDGE.md) still allows failure on a prescribed block at equality.
