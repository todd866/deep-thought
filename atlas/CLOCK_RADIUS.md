# When a continuous trajectory can do no better than one point

For the [odd-period clock bank](CLOCK_COMPLETION.md), consider a
measurement that can be approximated to arbitrary accuracy by inspecting
finitely many channels. Can a continuous curve track that measurement
within error E on **every positive dyadic time up to one**?

[ClockRadius.radius](ClockRadius.lean) gives an exact test in any metric
output space. Such a curve exists if and only if one closed ball of
radius E covers the observable range on the orbit closure. The centre
can be taken to be the curve's value at zero, even though the test never
asks for a prediction at zero.

## Why motion buys nothing under this test

Choose any target in the closure. Any finite selection of its channels
can be matched at arbitrarily early positive dyadic times, starting
from any other state in that closure. Those matches force any continuous
prediction near its starting value. If that starting value missed the
target by more than E, the error would persist on a sufficiently small
neighbourhood, contradicting the guarantee. Conversely, a constant
prediction at a covering centre works.

Theorems hit, collapse and static prove the more general statement for
loss functions whose strict violations persist under a small change in
the prediction and agreement on finitely many channels. No common
finite set of channels is imposed. The guarantee is non-strict and
does not presume that a smallest covering ball always exists.

This result does not limit a separate fit at each finite resolution,
a discontinuous predictor, or performance averaged over time. The
[period-three example](CLOCK_LIFT_COST.md) admits an exact smooth
rotation at any fixed depth. Its speed grows without bound with depth.

## The cost of adding coordinates

Use channels of periods 3, 5, 7, … with all initial phases zero.
Coordinate i reads +wᵢ at phase zero and −wᵢ otherwise. The all-positive
and all-negative sign patterns both occur, at ordinary ticks zero and
one. A centre c must cover w and −w. The average of the two squared
distances is ‖c‖² + ‖w‖². The centre zero attains squared error ‖w‖²
on every sign pattern, even when some combinations are unreachable.

Theorem finiteCost gives the exact minimum worst-case squared error
on the first d coordinates as the sum of their squared weights.
With unit weights the Euclidean errors are 1, 4 and 32 at dimensions
1, 16 and 1,024. The per-coordinate root mean square error stays at 1.
The growth depends on how the measurement is normalised.

Theorem infiniteCost requires **one** coordinatewise continuous
sequence-valued predictor and **one** squared error budget E across all
finite prefixes. It succeeds precisely when every partial sum of squared
weights is at most E. Thus infinitely many channels can have bounded
aggregate cost. For weights 1, 1/2, 1/4, … the least squared budget
is 4/3 by the geometric series. Unit weights admit no finite budget.

These are statements about the chosen modular sampling law and loss.
They do not assign a physical energy to a prediction error or require
the coordinates to be statistically independent.

Run `atlas/check-clock-radius.sh` for all six theorems with Mathlib.

## Bounded averages can hide arbitrarily large errors

At positive dyadic time n/2^k, channel j (starting at 1) gives a pulse of
height 2/√j if 2j+1 divides n, and zero otherwise. The denominator is
invertible modulo every odd period, so changing the representation of the
time leaves the pulse unchanged. Each positive sample has finite support.
At zero every channel fires, so we exclude zero from the average.

ClockMean.lean proves that predicting zero gives mean squared loss

    (1/N) ∑_{j=1}^d (4/j) floor(N/(2j+1)) ≤ 8/3

over the first N positive grid points. We sum over channels and average
only over samples. Taking d ≥ N captures the whole signal on that grid
segment. The bound follows by comparing each term after division by N
with (8/3)(1/j − 1/(j+1)) and telescoping.

Yet for every single coordinatewise continuous predictor on the real line,
every positive time window starting at zero and every finite loss budget,
some positive dyadic sample in that window exceeds the budget on a finite
prefix. The number of channels and grid resolution can grow. For the zero
predictor, choosing n as the least common multiple of the first d odd
periods gives loss 4 times the d-th harmonic number on that prefix.
Increasing k puts this same alignment arbitrarily close to zero.

On paper, the exact supremum of the zero predictor's mean is
8(1 − ln 2) ≈ 2.455. Dropping the floors gives the upper bound
∑ 4/[j(2j+1)] = 8 ∑ (1/(2j) − 1/(2j+1)) by the alternating log series.
For each fixed prefix take N = 2^k to infinity, then increase the prefix.
This sharper value and optimality among predictors are separate questions.
Only the 8/3 bound and the stated separation are claimed here as Lean results
alongside the supporting counting and support lemmas.

Run `atlas/check-clock-mean.sh` and `python3 -B atlas/check_clock_mean.py`.
The latter checks 91 grids and prefix combinations and prints the prefix
length, alignment index, peak loss and full-cycle mean for four examples.

## How much timing uncertainty hides a burst?

Take d channels and a window of W ≥ 1 consecutive positive sample indices.
Predict zero. Score each sample separately, then average the squared losses.
Equivalently, sample one uniformly random tick inside the window. The
window start can be any positive index.

ClockWindow.lean proves the exact worst window total. Dividing by W gives

    max mean = (4/W) ∑_{j=1}^d ceil(W/(2j+1))/j.

No channel can fire more than that ceiling count. Start at a common
multiple of all d periods and every channel attains its ceiling at once.
The remaining W−1 samples then have exactly the same total as the first
W−1 positive samples after the origin. Thus with H_d = ∑ 1/j,

    4 H_d / W ≤ max mean ≤ 4 H_d / W + (8/3)(W−1)/W.

Consequently the worst mean stays bounded along a growing family exactly
when H_d/W stays bounded. On paper, log(d+1) ≤ H_d ≤ 1 + log d for d ≥ 1
by integral comparison. So logarithmic growth of the window is sufficient,
and slower growth such as √log d leaves unbounded worst means. No
independence between channels is needed.

This concerns the zero predictor. It averages loss, not the signal before
squaring. It gives no guarantee for other noise laws or for a fixed
physical duration. A finite observation horizon may exclude the aligned
window at a fixed grid resolution. Increasing k can fit any finite block
into any positive initial time interval under this particular sampling law.

Run `atlas/check-clock-window.sh` for the four Lean results and
`python3 -B atlas/check_clock_window.py` for full-cycle checks up to d = 5.

## Can a better predictor beat the logarithmic window?

ClockMinimax.lean allows a separate time-only predictor for each channel
count d and width W ≥ 2. It must be continuous at zero and use the same
function on every dyadic grid. It can behave arbitrarily elsewhere.
The adversary selects any W consecutive positive grid points in (0,1]
at any resolution. We sum squared errors over channels and average over
ticks. Write a_j = 2/√j and q_j = ceil(W/(2j+1))/W, indexing from j = 1.

The least possible worst mean is

    V(d,W) = ∑_{j=1}^d (4/j) q_j (1−q_j).

A constant prediction a_j q_j achieves it. In a window with actual pulse
fraction p_j the channel loss is a_j² [q_j² + p_j(1−2q_j)].
Every p_j ≤ q_j ≤ 1/2, so simultaneous maximum counts give a worst case.

To see why a varying predictor cannot improve this, start at a common
multiple of every observed period. Hold the indices fixed while refining
the grid. The window shrinks towards zero and its pulse pattern stays
fixed. The predictions converge to f(0). Completing the square shows the
limiting loss is V plus the sum of (f_j(0) − a_j q_j)².
This also fixes the optimal value at zero for every optimal predictor.

Lean uses W = r+1 and total loss W V. The theorem gridScore connects
the scalar formula to the original bank, minimax characterises feasible
budgets, and harmonicFloor proves W V ≥ 2 H_d. Together with the zero
predictor upper bound, this preserves the logarithmic window criterion
even when the predictor is optimised.

A sharper paper consequence follows by separating j < W and j ≥ W.
For fixed W ≥ 2 every tail term has q_j = 1/W, giving
V(d,W) = 4(W−1) log(d)/W² + O_W(1).
For W = 1 the half-frequency argument fails. ClockRadius.finiteCost,
after translating the signed outputs, gives optimal loss H_d instead.

Continuity at the unsampled origin is substantive. On positive dyadics a
discontinuous decoder can use divisibility of the reduced numerator to
predict exactly. On any fixed finite grid even continuous interpolation
can fit every observation. These results concern a hierarchy of resolutions,
without access to a separate index, past observations or a physical clock law.

Run `atlas/check-clock-minimax.sh` to check all five public results.

## The obstruction is local throughout time

ClockLocal.lean removes the privileged role of the origin. Fix any open
interval (a,b) with 0 ≤ a < b. Only score windows entirely inside it.
For W ≥ 2, the same optimal mean V applies even if the predictor has
a finite right limit at just one interior point and is otherwise arbitrary.

Write c for the optimal constant vector from the preceding section.
At any t in [a,b) where the right limit L exists, the worst mean is at least

    V + ∑_{j=1}^d (L_j − c_j)².

To see this, take a common multiple M of all observed periods. Start
each window at the first multiple of M strictly after t in grid units.
The final tick is at most (M + W − 1)/2^k after t. Hence these windows
eventually fit in the interval. Every channel repeats the same aligned
pulse pattern across resolutions. The limiting prediction is L throughout
each shrinking window, which gives the displayed penalty exactly in the limit.

Consequently an optimal right-continuous predictor must equal c throughout
the interval on the observed channels. A predictor beating V must lack
a finite right limit everywhere inside. Even a single continuity point
rules out such an improvement. This is a necessary condition, not a
guarantee that erratic predictions help.

Exact real time still determines the pulses. For a positive dyadic time,
reduce the fraction and check the numerator against each odd period.
This works because removing factors of two preserves divisibility by
odd numbers. No separate index is needed if arbitrary discontinuities
and exact timestamps are allowed. The example therefore separates exact
decodability from regularity of the decoder. It does not imply information
destruction or an experimental bound at fixed time resolution.

Run `atlas/check-clock-local.sh`. The Lean scores are totals, so the
penalty in the code is W times the displayed mean penalty. The earlier
ClockMinimax checker also now audits the exported constantScore identity.
