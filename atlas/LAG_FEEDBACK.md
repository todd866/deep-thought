# Ten readings of the same population

Take 19 magnitudes in [0,96]. Each probe at t reports the sum of the excesses max(x−t,0). We want the median. The number of inputs and requested rank are known in advance.

| Ten probe readings | Absolute median error |
|---|---|
| Five adaptive pairs, up to 0.2 error per reading | At most 127/64 ≈ 1.9844 |
| Any ten fixed thresholds, exact readings | At least 36/5 = 7.2 on some population |

These are separating bounds. They leave room for better algorithms and stronger lower bounds. The fixed design may use any deterministic decoder of its readings. The adaptive design uses one comparison bit per pair to choose the next pair. It requires a stable population or faithful replay over five rounds. Fixed probes can operate in parallel and their results can be reused for other ranks. The comparison counts scalar readings only.

## Feedback rule

Let x have k entries at least as large before it and all remaining entries after it at most as large. Given an interval with centre c and radius w/2+r, read thresholds c−w/2 and c+w/2. Choose w greater than four times the absolute error allowance and no greater than the domain length L.

If the drop reaches (k+½)w, then x exceeds the lower threshold. Shift c up by r/2. Otherwise x lies below the upper threshold and we shift c down by r/2. In either case halve r. The [comparison proof](LagGrid.lean) works even when errors change on every round. Starting at c = L/2 and r = (L−w)/2 gives a worst-case bound of w/2 + (L−w)/2^(q+1) after q rounds. Here w = 1, k = 9 and q = 5.

## Why even perfect fixed probes can miss

Partition [0,96] into six intervals of length 16. At most ten fixed probes leave some interval [A,B] with at most one strictly interior threshold c. Use c=A if there is none. With u=(9B+c)/10 and v=(9A+c)/10, compare ten copies of u plus nine copies of A against nine copies of B plus ten copies of v.

Every fixed reading agrees by the [detector geometry argument](LAG_GEOMETRY.md). The median gap u−v is 14.4. The midpoint of the two possible readings at unqueried thresholds can be used to extend the shared observations without affecting the argument. The proof allows the fixed design to know the population size before it picks thresholds.

[Lean](LagFeedback.lean) verifies the recursion, the finite counting argument and both numerical bounds. Median positions follow by counting repetitions. The [tests](test_lag_feedback.py) explore all feasible feedback branches on 194 sample populations and construct exact collisions for 66 fixed layouts. Run `sh atlas/check-lag-feedback.sh` and `python3 -B -m unittest atlas.test_lag_feedback`.
