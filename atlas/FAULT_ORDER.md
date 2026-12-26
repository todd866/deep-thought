# No fixed measurement order decides collective memory

In the [shared fault model](SHARED_FAULT.md), draw a hidden bias Z in
[0,1] afresh at each memory boundary. Conditional on Z, cells flip
independently with probability (1−Z)/2. Use one parallel panel per
boundary. Success means exactly uniform sampling of the balanced history
classes for at least two layers. Arbitrary encoding and decoding and full
access to visible labels are permitted under the [channel rules](NOISY_DIRECTION.md).

**For every positive integer d, two populations can agree on the complete
fault law of every d or fewer cells, with 49% individual errors, while
one fails at every finite size and the other succeeds at finite size.**
The pair depends on d. No claim is made that one fixed pair agrees at
every order.

There is also a sharp growth exponent. Require that the failing population
has at least 4/5 probability of Z = 0. Among all matching pairs with
this requirement, the smallest successful panel size N satisfies

    (4/225)(d+1)^4 ≤ N ≤ 121203 d^4.

The constants are loose. The fourth power applies to this model and
fixed margin of failure. For example at d = 100 the lower bound is
1,849,963 cells after rounding up. The upper bound is over twelve trillion,
a sufficient size derived analytically, not a simulated experiment.

## From observations to moments

Any specified h-flip pattern on n cells has probability

    E[((1−Z)/2)^h ((1+Z)/2)^(n−h)].

Thus matching moments through degree d suffices. Conversely the expected
product of the signs of n distinct errors is E[Z^n], giving necessity.
Even adaptive selection of at most d distinct cells at a boundary
cannot distinguish such populations, since each transcript fixes a pattern.

## Why a smaller panel cannot resolve the gap

Write L = d+1. At z = sin²(θ/2), 0 ≤ θ ≤ π, set

    K(z) = (sin(Lθ/2)/(L sin(θ/2)))²,       K(0) = 1.

This is the squared modulus of the average of L successive unit complex
phases. Hence 0 ≤ K ≤ 1. Expanding the squared modulus gives a linear
combination of cos(jθ) for 0 ≤ j ≤ d. The cosine recurrence makes this
a polynomial of degree at most d in z, and z K(z) ≤ 1/L². Its expectation
under the successful law is at least 4/5 by moment matching.

Fix two panel inputs. At bias z let D(z) be the total variation between
their output laws. For inputs differing at h ≤ n positions the sum of
geometric means of output probabilities is (1−z²)^(h/2) by independence.
Factor each probability difference as the difference of square roots
times their sum and apply Cauchy–Schwarz. This gives

    D(z) ≤ √(1−(1−z²)^h) ≤ √n z.

Since D,K lie in [0,1], D+K ≤ 1+DK ≤ 1+√n/L². Averaging gives
E D ≤ 1/5+√n/L². The distance of the mixed output laws is at most
E D. The channel must admit some input pair with distance at least
1/3 by the [private memory bound](NOISY_DIRECTION.md). Rearrangement
gives the claimed lower bound. The argument allows any mixing law.

## An explicit matching pair

Use d+2 increasing rational nodes

    0,   1/(201d²),   j²/d² for j = 1,…,d.

Give node z signed weight 1 / ∏_{y≠z}(z−y). For every polynomial of
degree at most d the signed sum vanishes. Indeed interpolate at these
nodes and compare the coefficient of degree d+1. The interpolation
identity follows since the difference has at least d+2 roots and degree
at most d+1. For the monomial of degree d+1 the signed sum equals one,
so the next order really does distinguish the pair.

Signs alternate. Normalise the two signs separately to probability
laws A and B, with zero in A. The two pre-normalisation masses agree.
To bound the atom at zero, divide the absolute weight at j²/d² by the
absolute weight at zero. Cancelling common factors gives

    rⱼ = 2(d!)² / ((201j²−1)(d−j)!(d+j)!) ≤ 1/(100j²).

Here the product of |j²−i²| over i from 1 to d except j is
(d−j)!(d+j)!/(2j²), by factoring into differences and sums. The
factorial ratio is at most one by pairing the d−j+1 through d factors
against the d+1 through d+j factors. Summing rⱼ gives at most 1/50
by 1/j² ≤ 1/(j(j−1)) for j ≥ 2. Therefore A assigns at least 50/51 to
zero. Its mean μ is at most 1/(100d) by summing rⱼ j²/d².

Mix each law with the same additional atom of weight 1/10 at
z* = 1/5−9μ, keeping 9/10 of the original. This lies between 0.11 and
0.2 and sets the common mean to 1/50, hence the common 49% flip rate.
The new A still puts more than 4/5 at zero. No pair of input words
can have output distance above 1/5 because that regime erases every
distinction. The new B always has bias at least 1/(201d²).

On B repeat the direction sign and decode by majority with fair ties.
Conditional on z the signed sample mean has variance at most 1/n.
Chebyshev bounds the error by 1/(nz²), at most 1/3 for the stated
upper size. Symmetry and the calibrated extra flip then give exact
uniform sampling. Lower and upper bounds together establish the exponent.

## Verification

[Lean](FaultOrder.lean) checks the pointwise tradeoff, its weighted sum,
the quartic rearrangement and two weight inequalities. The polynomial,
interpolation and probability reductions are on paper. [Audit](check-fault-order.sh).
[Exact code](fault_order.py) and [tests](test_fault_order.py) check all
pattern counts through d = 12, selected rational examples through d = 100,
and the first differing order. No priority or physical universality claim.

[At the exact failure threshold](FAULT_EDGE.md), the minimum over matching pairs grows only linearly.
