# The cost of one almost perfect readout

In the [late-question model](LATE_QUERY.md), let the d required fractions
of ideal contrast be 1−δⱼ, with δⱼ > 0 and Σδⱼ ≤ 1−c for fixed c > 0.
The minimum peak number of register states is

    Θ(∏ⱼ √(m/δⱼ)).

Constants depend only on d and c. For two streams, compare deficits
(1/(4m), 1/4) with two equal deficits of the same total. The first
costs order m^(3/2), the second order m. The aggregate contrast alone
misses a factor of √m. The [crossover result](WIDTH_CROSSOVER.md)
assumed a uniform gap below perfect contrast in every channel.

## Lower bound

Use [backward decoders](INTEGER_WIDTH.md) with weights
wⱼ = 1 + c/(4dδⱼ). Let L = Σwⱼ and Mᵢ be the maximum weighted sum
of decoder moduli over reachable states. The initial weighted deficit
L−M₀ is at most Σwⱼδⱼ ≤ 1−3c/4. As before M is nondecreasing and
bounded by L. Some round has gain g = Mᵢ₊₁−Mᵢ ≤ 1/m.

Align a maximising old state. The weighted projected score F selected
by the update has mean Mᵢ and is bounded by Mᵢ₊₁. Let p be the chance
that F ≥ Mᵢ−c/(4m). The mean deficit from Mᵢ₊₁ gives

    (1−p)(g+c/(4m)) ≤ g,   so p ≥ c/(4+c).

For any fixed candidate capable of that score, with radii rⱼ, we have
Σwⱼ(1−rⱼ) ≤ 1−c/2, so every rⱼ ≥ c/2. Each angular loss
wⱼrⱼ(1−cos uⱼ) is at most g+c/(4m) ≤ (1+c/4)/m because the
candidate's weighted sum of moduli is at most Mᵢ₊₁. The independent
uniform angles and the same cosine bound as in the integer proof give

    c/(4+c) ≤ p ≤ W ∏ⱼ √((1+c/4)/(mcwⱼ)).

This holds even for m = 1. Since wⱼ ≥ c/(4dδⱼ), it gives the lower
bound without assuming any independence after candidate selection.

## Attainment

Track all streams with separate cyclic grids of sizes
ceil((22/7)√(m/(6δⱼ))). Each retains sinc(π/grid size)^m ≥ 1−δⱼ
by the quadratic sine bound and Bernoulli's inequality. Their Cartesian
product works even at intermediate scalar updates.

[Lean](WeightedWidth.lean) verifies the initial budget, existence of a slow
round, coverage and radius inequalities.
The probability and construction arguments are analytic.
[Code](peak_width.py) rounds the lower bound up and computes the grids
using exact rational arithmetic. [Tests](test_peak_width.py) check
permutations, retention and a deficit smaller than machine epsilon.

[Two unequal readouts](RARE_READOUT.md) also allows the second required
contrast to vanish as the first approaches perfection.
