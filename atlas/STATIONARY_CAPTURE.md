# What permanent capture costs a stationary model

The [alternating update](BEAT_CAPTURE.md) f(x) = 1 − x² is invertible on [0,1]. Almost every starting point under a uniform initial distribution approaches the endpoint cycle. That initial distribution changes under the update.

Now take any state space with a probability distribution preserved by its update T. Let X be a measurable scalar readout in [0,1]. The rest of the state can have arbitrary dimension. The argument needs neither invertibility of T nor independence of the hidden variables.

## Exact dynamics

If X(Tw) = f(X(w)), the stationary readout distribution is concentrated on

    0,  (√5 − 1)/2,  1.

The two endpoints have equal probability. Any remaining mass sits at the fixed point. These mixtures are realised on the scalar system by putting that mass at the fixed point and splitting the remainder evenly between the exchanged endpoints.

The key identity uses L(x) = |1 − x − x²| and D(x) = x(1 − x)L(x).

    L(f(x)) − L(x) = D(x) ≥ 0.

The mean change in L must be zero at stationarity. Hence D vanishes almost surely. The Lean theorems `support` and `balanced` establish the restrictions. Typical trajectories under an invariant law can already alternate. They cannot sample an extended approach to the cycle with positive stationary probability.

## What survives model error

Let ε be the mean absolute one-step discrepancy between X(Tw) and f(X(w)). Since L is 3-Lipschitz on the interval, `cost` and `concentration` give, for τ > 0,

    E[D(X)] ≤ 3ε
    P(D(X) ≥ τ) ≤ 3ε/τ.

For any observed sequence x₀,…,xₙ in the interval, `finiteWindow` also gives

    average D(xᵢ) ≤ 1/n + 3 average |xᵢ₊₁ − f(xᵢ)|,   0 ≤ i < n.

This last inequality is deterministic. It requires no stationarity or long-run sampling assumption. Small discrepancy constrains occupancy near all three zeros, including the unstable fixed point. The discrepancy is a model residual, with no implied energy units.

## A separate test for continual formation

For any measurable region, stationary probability entering in one update equals probability exiting. In particular, when every update error is at most 3/80, the alternating bands of the earlier model cannot be left. Thus the stationary probability of entering them from outside is zero (`flux`, `noEntry`).

An observed positive entry rate into a supposedly permanent regime would challenge stationarity, permanence, or the observation model. A system with entries and exits can maintain a stationary population of long-lived structures. Keeping track of exits is essential when testing a formation mechanism.

[Lean source](StationaryCapture.lean) · [Exact rational controls](test_stationary_capture.py)

Run `sh atlas/check-stationary-capture.sh` and `python3 -B -m unittest atlas.test_stationary_capture`.
