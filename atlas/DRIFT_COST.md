# One shared direction bit can make a phase record useful

Assume n independent unit phases. We record all present cosines and
k additional continuous real measurements of the initial phases. Each
oscillator then rotates by the same angle, either +d or −d, where
0 ≤ d ≤ π/2. We know d. The sign is independent of the choice of
measurement and both signs must be handled for every starting state.

| Information available at prediction | Optimal worst-case total squared cosine error |
| --- | ---: |
| Sign hidden | n sin²(d) |
| Sign given after recording | (n−k) sin²(d) |

The difference is k sin²(d). At a quarter-turn, one bit makes k units
of worst-case error avoidable. It tells the decoder how to use the
existing measurements. It carries no individual phase values.

## Why both bounds are exact

With all phases initially at π/2, the two directions give future cosine
vectors with opposite entries ±sin(d). Any single prediction incurs at
least n sin²(d) error on one of these futures, even with the full initial
state. Predicting each current cosine times cos(d) attains the bound.

When the direction is supplied, the same k sine measurements work for
either choice. The [forecast theorem](PHASE_FORECAST.md) proves the
matching lower bound even if the direction were supplied earlier.

The two formulas also hold if each rotation independently ranges over
[−d,d] and either the whole vector stays hidden or the whole vector is
revealed to the decoder. The one-bit interpretation applies only to
the two common directions. These are worst-case statements with no
probability model.

## How fast can a known change affect optimal error?

For two known rotation vectors differing by at most d in every component,
the absolute change in optimal total squared error is at most

    (n−k) sin(d).

The bound is attained by changing every angle from π/4−d/2 to π/4+d/2.
It follows from the sine difference identity and reusing a subset of
n−k omitted coordinates from the first problem. Apply the bound both
ways. For constant rate changes bounded by δ over duration T, take
d = δT when δT ≤ π/2. This limits the [long-time effect](TIGHT_BAND.md)
at a fixed time.

[Lean proof](DriftCost.lean) checked by `sh atlas/check-drift-cost.sh`.
Run `sh atlas/check-tests.sh -p test_drift_cost.py` for numerical tests.
