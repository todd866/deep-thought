# When one phase must be precise and the other barely readable

Take the [late-question model](LATE_QUERY.md) without a path entropy
constraint. The two fractions of ideal contrast are 1−δ and b, where
0 < δ,b ≤ 1/4. Both may change with the horizon m. Questions have
separate guarantees. Small b means low required contrast, regardless
of the frequency of the question.

The optimum peak state count is within absolute constant factors of

    max{√(m/δ), m √(b/δ)}                       if b ≥ δ,
    max{√(m/δ), min{m, √(m/(δ−b))}}            if b < δ.

For example, at δ = 1/m and b = 1/√m the cost is order m^(5/4).
Always tracking both with a fixed positive second contrast would
cost order m^(3/2) by [unequal precision](WEIGHTED_WIDTH.md).
At b = δ = 1/m² even the first channel alone costs order m^(3/2).
Total contrast is then exactly one, showing why the fixed-target
qualification in the [integer result](INTEGER_WIDTH.md) matters.

## Lower bounds

The one-channel weighted bound gives Ω(√(m/δ)) throughout. An unused
fresh angle does not change the fixed-candidate probability estimate.
For b < δ use the lower proof of [finite shortfall](WIDTH_CROSSOVER.md)
at k = 1 and ε = δ−b. Its drift only uses the target sum. For
δ ≤ b < 4δ the integer proof applies since the sum is at least one,
giving Ω(m), sufficient since √(b/δ) < 2.

For b ≥ 4δ weight the first decoder by L = b/(2δ) ≥ 2. The maximal
weighted sum M of decoder moduli starts at least at L+b/2 and rises
to at most L+1. In one step write h = M_next−L, and take

    t = √(Lh)/(16W),

where W is peak width. Thus 0 < h ≤ 1 and t ≤ L/4. As in the
integer proof, align the old maximiser. For a fixed next candidate
whose projected score can reach M_next−t, its weighted radii x,y
satisfy x+y ≥ L+h−t, x ≤ L and y ≤ 1. Thus x ≥ L/4.
When t < h/2 we also have y ≥ h/2.

Each angular loss is at most t on this event. Its probability for a
fixed candidate is bounded by √(2t/L) times √(t/h) when t < h/2.
Otherwise use only the first factor and 1 ≤ √(2t/h). In either case
the probability is at most 2t/√(Lh). A union over W candidates gives
at most 1/8, so M_next−M ≥ t/2. Dividing by √h+√(M−L) shows that
√(M−L) increases by at least √L/(64W) each round. Its range lies
in [0,1], giving W ≥ m√L/64.

## Deterministic schedules

Choose the branch by membership of the very first angle in a fixed arc
of probability p. Keep separate registers per branch. To track a phase
at conditional loss at most e ≤ 1/2 use w = ceil(4√(m/e)) equally
spaced bins. Sum nearest bin indices modulo w and decode with the
sign of the cosine after adding the test angle. Ignore unused streams
and answer a constant sign for them.

Even conditional on the arc, first-round rounding costs at most
π²/(2w²) in expected cosine loss, pointwise. Later errors are independent
uniform bin residuals and multiply the expected cosine by sinc(π/w)
per round. Thus total loss is at most 16m/w², including for m = 1.
No independent branch coin is assumed.

* If δ−b ≥ 1/m, set p = (δ+b)/2. Track only the second phase on
  the arc and only the first outside it, both at loss (δ−b)/2.
  Both requirements hold and width is O(√(m/(δ−b))).
* Otherwise set p = 2b. On the arc track both, at losses
  min(1/2,δ/(4b)) and 1/2 respectively. Off it track only the first
  at loss δ/2. The first expected loss is at most δ and second
  contrast at least b. Width is O(√(m/δ) + m max(1,√(b/δ))).

[Lean](RareReadout.lean) verifies the two radius reductions and both
branch budgets. The continuous probability estimates remain analytic.
[Schedules](rare_readout.py) and [tests](test_rare_readout.py) certify
the achievable contrasts using rational arithmetic.

[Uniform guarantees](UNIFORM_HISTORY.md) quantify the cost of requiring
positive contrast separately on every input history.
