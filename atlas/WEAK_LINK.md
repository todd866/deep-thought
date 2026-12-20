# When a connected ring loses its winding barrier

Consider the [one-turn ring](WINDING_BARRIER.md) with arbitrary positive link stiffnesses. A winding with a positive energy barrier exists exactly when every link accounts for **less than half the total compliance**. Compliance is the reciprocal of stiffness. A single link can eliminate the barrier while remaining connected.

## The exact threshold

Let cᵢ be compliance, C its sum, pᵢ = cᵢ/C and p the largest share. In turns, the energy is the sum of squared shortest link differences divided by their respective cᵢ. Lean uses energy multiplied by C, so the normalised weights are 1/pᵢ.

Start with signed differences xᵢ in [−1/2,1/2] summing to one. For any such starting configuration with energy E₀, the least possible peak along a continuous path to alignment is

    max(E₀, 1 / (4 C p (1−p))).

When p < 1/2 the distribution xᵢ = pᵢ is an admissible start with energy 1/C. It minimises energy in the one-turn sector by weighted Cauchy–Schwarz. Its barrier above the starting energy is

    (1−2p)² / (4 C p (1−p)).

When p ≥ 1/2 every admissible start already costs at least the transition value. There is a path to alignment never exceeding its starting energy. The formula for the relaxed barrier above must not be extrapolated past the threshold. For p > 1/2 the proposed relaxed state would put more than half a turn on one link.

## Why the weakest link wins

A continuous lift ending at alignment has integer link values summing to one. At least one link must cross half a turn. At that point the other links must collectively carry at least half a turn in magnitude after wrapping. The least expensive distribution spreads this remainder in proportion to their compliances.

A crossing at link j therefore costs at least 1/(4 C pⱼ(1−pⱼ)). The largest compliance share minimises this value because any two shares sum to at most one. For an attaining path, interpolate from the start to the half-turn configuration at that link, then to a full turn there and zero elsewhere. On the second segment subtract one turn on the chosen link. Convexity on each segment bounds the peak.

## One weak connection

For m ordinary links of stiffness one and one link of relative stiffness s ≤ 1, the threshold is s = 1/m. Above it, the barrier is (ms−1)² / (4m(1+ms)). At and below it, the barrier vanishes. With 99 ordinary links this happens at about 1.01% relative stiffness.

There is a second limit. If s = 2/m, a protected state exists for each m ≥ 2, yet the barrier is only 1/(12m). Increasing the population need not preserve a fixed barrier. The earlier nonzero limiting barrier assumed fixed, identical link strengths.

[Lean](WeakLink.lean) proves the normalised minimax formula and the threshold for continuous lifted paths. [Exact checks](test_weak_link.py) cover unequal arrays, rescaling, both sides of the threshold and the single defect. Run sh atlas/check-weak-link.sh and python3 -B -m unittest atlas.test_weak_link.

This is a potential-energy result for a specified quadratic interaction. A path below a budget does not supply a dynamical law, a spontaneous transition rate, maintenance power or a thermodynamic erasure cost.
