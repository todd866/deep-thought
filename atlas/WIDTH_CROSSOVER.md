# How much shortfall changes the memory exponent

Consider two equally weighted late questions. With m = 4096 rounds,
the [adaptive packing](peak_width.py) uses 27,555 states at two half
targets and 1,859 at two targets of 63/128. These are construction
sizes. Only the asymptotic order of the optimum is established below.

In the [same model](INTEGER_WIDTH.md), fix d and 1 ≤ k < d. Allow
targets in (0, 1−c] for fixed c > 0 to vary with m. Let their sum be
k−ε with 0 ≤ ε ≤ 1/4. Uniformly over these targets,

    W_min = Θ(min{(m/ε)^(k/2), m^((k+1)/2)}),

taking the first term as infinite at zero. The two costs agree when
ε = m^(−1/k).

## Lower bound

Keep the maximal decoder score M from the integer proof. When the
next score is at most k, set t = W^(−2/k)/(4d). A candidate within t
of that score has sum of radii at least k−1/4−t > k−1/2.
Hence at least k radii are ≥ 1/(2d). The same independent-angle
estimate bounds the chance that any candidate is this close by
W(dt)^(k/2) = 2^(−k). So the score rises by at least t/2.

Once M exceeds k the integer proof gives potential drift at least
W^(−2/(k+1))/(16d). To combine these statements in
[Lean](WidthCrossover.lean), substitute

    x = 8d W^(2/k) (M−k),
    p = 16d W^(2/(k+1)) max(M−k,0)^(k/(k+1)).

Use x until the crossing and 1+p afterwards. The unit offset pays
for the crossing even if both drifts are unavailable on that round.
The combined quantity increases by at least one each round, giving

    m ≤ 8d ε W^(2/k) + 1 + 16d² W^(2/(k+1)).

For m ≥ 2 at least one variable term reaches m/4. Inverting gives
the stated lower bound. For m = 1 use W ≥ 1. Lean verifies the
combination and telescoping conditional on the drifts.

## Matching schedules

Use [cyclic packing](PEAK_WIDTH.md) with r slots. Write S = k−ε and
q = (1+max(maxⱼ αⱼ, S/r))/2. Taking

    w ≥ max(2, π√(m/(6(1−q))), d/(r−S/q))

ensures sinc(π/w)^m ≥ q by the quadratic sine bound and Bernoulli's
inequality. Rounding each active count up therefore consumes at most
w positions per channel and rw positions overall. Distinct masks
cost at most 2^d w^r states in total.

For ε < m^(−1/k), choose r = k+1. Both denominators are bounded
away from zero, so w = O(√m) suffices. Otherwise choose r = k.
Then 1−q = min(1−maxⱼ αⱼ, ε/k)/2 is at least a constant times ε,
and k−S/q ≥ ε/2 since kq ≥ k−ε/2. Thus
w = O(√(m/ε) + 1/ε) = O(√(m/ε)) as mε ≥ 1.
This gives the smaller cost in each regime. The switch optimises
order only. Call packed with adapt=True to exercise it.

[Unequal precision](WEIGHTED_WIDTH.md) treats individual targets approaching
one when total deficit stays uniformly below one.
