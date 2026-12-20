# Which disturbances does a network resist?

Use the [same network](MOMENT_NETWORK.md) with m sites of each sign and
E > 0 cross-links. Let g be the sum of positive-site disturbances minus
the sum of negative-site disturbances. The readout error is |g|/(2m).

[Lean](MomentEnergy.lean) gives two different requirements for attaining
the universal lower bound on worst-case error.

| Constraint | Best possible worst-case error | Exact condition for equality |
| --- | --- | --- |
| Every linked difference has magnitude ≤ d | d/2 | Perfect opposite-sign matching |
| Sum of squared linked differences ≤ B | √(B/E)/2 | Each site has E/m opposite-sign neighbours |

Here d and B are positive. Every listed link contributes once to the
sum. The second row expresses the homogeneous inequality checked in
Lean, E g² ≤ m² times the sum of squared differences. This benchmark
need not be attainable when E is not divisible by m. The squared sum
is a mathematical disturbance budget. No physical energy law is assumed.

## Why degree matters

A constant offset t on one group and zero on the other gives g = mt and
squared sum E t². Every network therefore faces the same benchmark for
its link count. Now add t to all positive sites of any existing profile.
Differences within each group stay unchanged. The quadratic terms cancel
in the proposed inequality. For the result to hold for all real t, the
linear coefficient must vanish.

That identity requires the cross-link sum of signed differences to equal
(E/m)g for every profile. Testing one site at a time forces equal degrees
on both sides. Conversely, with equal degrees, subtracting the mean
difference g/m leaves a nonnegative sum of squares that proves the bound.

## Losing one link

With at least two sites per group, deleting any one cross-link from a
regular graph breaks exact equality with the benchmark for the remaining
link count. Yet a complete bipartite graph retains a perfect matching
after any single loss. The four-site square with one edge removed already
distinguishes the two tests.

This is a loss of exact optimality. The theorem supplies no lower bound
on how large the practical degradation is. To restore equal degrees by
deletions alone, at least m cross-links in total must go. Removing a
whole perfect matching achieves that count.

Run `sh atlas/check-moment-energy.sh` from the repository root.
