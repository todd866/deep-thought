# How much does exact synchrony cost?

At the [minimum quadratic action](PHASE_ACTION.md), every tail link reaches
opposition at exactly the midpoint if all mode weights are positive and
summable. [StaggeredAction.lean](StaggeredAction.lean) shows this timing
conclusion is fragile.

**For every positive relative allowance ε, there is an admissible path
costing at most (1+ε) times the minimum on which no two links reach
opposition at the same instant.** Every tail link still reaches opposition.
The infimum with exact coincidences forbidden is therefore the unrestricted
minimum, but it is unattainable under that restriction.

## Construction

Retain the third-turn endpoints, unit duration and mismatch cap 2·2⁻ᴺ.
For 0 < c ≤ 1 and mode j set aⱼ = c·2^(-max(N,j)). Replace the constant-speed
angle θⱼ t by

    θⱼ (t + aⱼ min(t,1−t)),        θⱼ = (2π/3)·4^max(N−j,0).

This advances the first half and slows the second. The first N links stay
aligned. Each later link j reaches opposition precisely at

    tⱼ = 1 / (2(1 + c·2⁻ʲ/3)).

These instants are distinct and converge to 1/2 from below. The two half
intervals give squared-speed cost θⱼ²(1+aⱼ²) before weighting. Refining
the grid cannot increase it further. The fractional increase is at most
c², even when timing differences are first order in c.

## What remains stable

For **any** admissible path with excess action at most δ above the minimum,
let fⱼ be its continuous unwrapped angles starting from zero. Then

    ∑ⱼ wⱼ (2 fⱼ(1/2) − fⱼ(1))² ≤ δ.

This controls weighted deviation from each mode's own halfway angle.
The constructed paths saturate the midpoint penalty mode by mode.
Small weights permit larger individual deviations. The bound does not
force exact coincidence or a universal minimum gap between events.

This differs from the [serial route](PHASE_SLIPS.md), which permits only
one disturbed link at a time. Here many links are close to opposition
together. Even one time bin of positive width immediately before the
midpoint contains infinitely many distinct events. A clock with that
resolution can register them together.

Lean checks `nearOptimal`, `timing`, `distinct`, `crosses`, `clustering`,
`exactBill` and `stability`. Run `sh atlas/check-staggered-action.sh`
and `sh atlas/check-tests.sh -p test_staggered_action.py`. Exact rational
controls include two different times that round to the same binary64 value.
