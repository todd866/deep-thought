# Two readings of one state

Each threshold t returns the sum of the excesses max(x−t,0) across the current population. A pair samples one common state. Between pairs, every member may change. Only the chosen rank has a drift bound.

For 19 values in [0,96] we estimate the median. Error bounds are in the same units as the inputs.

| Measurement model | Median | Worst-case absolute error |
|---|---|---|
| Five adaptive pairs, each reading accurate to 0.2 | Stationary | At most 127/64 ≈ 1.9844 |
| Same pairs | Moves at most 5 per transition | At most 427/64 ≈ 6.6719 on the final median |
| Any number of isolated exact readings, one per state | Stationary | Exactly 43.2 in the adversarial model |

The isolated case permits all other values to change between probes in response to the chosen threshold. A deterministic schedule also allows the construction to be prepared in advance by simulating its queries. The theorem makes no claim about independent random variation or private random queries against an oblivious process.

## How old motion is discounted

Use the [feedback comparison](LAG_FEEDBACK.md) with a window w wider than four times the readout error. If the current range has radius w/2+r, one pair shrinks the bound to w/2+r/2. Before the next pair add the permitted drift to r/2. Clamp the new centre so both thresholds stay in range. This cannot spoil the bound because the true rank lies in the domain and the radius is at least w/2.

For five pairs at width 1 on [0,96], the final error is at most

    127/64 + d₀/16 + d₁/8 + d₂/4 + d₃/2.

These are advance bounds on median movement. The schedule uses them, not the hidden median. Old motion contributes less because more subsequent pairs are available to refine the estimate.

## The exact price of isolated readings

For 2n+1 inputs in [0,L], n positive, the two following populations produce identical responses for every chosen t ≥ 0.

* One fixed population has n+1 copies of nL/(n+1) and n zeros.
* The other has n copies of L−min(t,L)/n and n+1 zeros. Its median stays zero.

For t ≤ L both responses are max(nL−(n+1)t,0). Above L both vanish. Even a decoder given this entire response function has worst-case error at least nL/(2(n+1)). The matching upper bound needs one exact reading at threshold zero. For total S and median x, (n+1)x ≤ S ≤ (n+1)x+nL. Return (S−nL/2)/(n+1).

The obstruction arises because the second population can change its nonmedian entries for each query. Two simultaneous thresholds force both readings to use the same entries. This provides a mathematical reason to test paired observations in changing systems. It does not establish a biological mechanism.

[Lean](LagTracking.lean) verifies the recursion, weighted drift bound, response identity and matching isolated bounds. Median positions in the two populations follow by counting. [Exact arithmetic tests](test_lag_tracking.py) exercise 405 changing histories and 1,204 threshold comparisons. Run `sh atlas/check-lag-tracking.sh` and `python3 -B -m unittest atlas.test_lag_tracking`.
