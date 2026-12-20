# How detector placement controls resolution

Take magnitudes in [0,L] and any set G of thresholds in that range. Each reading sums max(x−t,0) over the magnitudes with absolute error at most ε. The input count is known. As in [the uniform grid](LAG_STAIRS.md), we seek an error guarantee for every rank over arbitrarily large finite populations. This model allows adversarial readout errors and assumes exact accumulation.

**The optimal uniform error is half the supremum of the lengths of intervals whose strictly interior thresholds span at most 4ε.** Zero or one interior threshold qualifies automatically. Endpoints are excluded. A finite set only requires checking candidate endpoints in G together with 0 and L.

## Why this works

For the (k+1)st largest magnitude compare two readings at a < b with b−a > 4ε. If their drop reaches (k+½)(b−a), the magnitude exceeds a. Otherwise it lies below b. This is the [two-threshold comparison](LagGrid.lean). Two possible values x < y for the same record cannot contain such a pair strictly between them. Taking the midpoint of the range of possible values therefore attains the bound. For finite grids, intersecting the resulting inequalities and [returning the midpoint](test_lag_geometry.py) also works. Any interior pair wider than 4ε would have cut that intersection.

Conversely, take a qualifying interval [A,B]. Let c be the midpoint of its interior threshold range, or A if empty. For n ≥ 1 define

    u = (nB+c)/(n+1)        v = (nA+c)/(n+1).

Compare n+1 entries u and n entries A against n entries B and n+1 entries v. Their medians approach B and A. Their summed readings agree outside the open interval. Inside, the difference in absolute value is bounded by |c−t| ≤ 2ε at each sensor. The midpoint of the two curves is a permitted observation for either list. Thus every decoder fails at any radius strictly below half the interval length for sufficiently large n.

## Four detectors

For positions 0, a, b, L with 0 < a < b < L, the exact error is

    L/2                  when b−a ≤ 4ε
    max(b,L−a)/2         when b−a > 4ε.

For L = 12 and ε = 0.25, equally spaced positions give error 4. Choosing 5 and 7 gives 3.5. Choosing 5.5 and 6.5 gives 6. With a fixed separation the best pair is centred. For 4ε < L the infimum over positions is L/4 + ε, approached from above as separation decreases toward 4ε. It is unattainable because equality permits the common observation. This makes a margin for uncertainty in the noise bound important.

The same interval rule recovers the uniform staircase by counting interior points. For a dense threshold set it gives min(L/2, 2ε). These are consequences of the geometry within this model. Physiological receptors need separate assumptions about range, saturation, noise and cost.

[Lean source](LagGeometry.lean) verifies the upper bound, the adversarial construction and the four-detector interval comparisons. Median positions follow by counting the repetitions. Run `sh atlas/check-lag-geometry.sh` and `python3 -B -m unittest atlas.test_lag_geometry atlas.test_lag_stairs atlas.test_lag_grid atlas.test_lag_spectrum atlas.test_lag_band`.
