# Reliable decisions without a common deadline

The [passive decision criterion](MOMENT_DECISION.md) has a consequence
for code formation. When two classes share a limit point, every continuous
encoding into the state cube preserves a common limit point. This includes
any fixed finite sequence of continuous transformations. The earlier
sensor cannot then support a robust decision terminating on every possible
reply stream.

[Lean](MomentCommit.lean) also gives an alternative under different
assumptions. Take a nonzero scalar x in [−1,1], apply the exact update
below repeatedly, and observe the current scalar directly. Only readings
carry error. The update is independent of those readings.

    F(x) = 2x/(1+|x|)
    Fⁿ(x) = 2ⁿx/[1+(2ⁿ−1)|x|]

The update preserves sign, maps the interval into itself and is invertible
at each finite step. The exact inverse after n updates is
y/[2ⁿ−(2ⁿ−1)|y|]. This is mathematical reversibility.

## When to register an answer

Suppose each reading y has absolute error at most η. Wait for |y| > η,
then report its sign. Every such answer is correct. For η < 1/2 every
allowed input and every admissible error sequence eventually produces a
decision. For η = 1/4 a reading is guaranteed to clear the threshold once
(2ⁿ+1)|x| > 1. An input of magnitude 0.001 therefore needs at most ten
updates.

No positive error allowance admits a common finite deadline. For any
chosen deadline, some opposite inputs can both produce all-zero readings
through it. Zero itself is excluded, and the rule can wait forever on the
all-zero stream. This explains why the earlier all-streams result survives.

## Why half is sharp

At η ≥ 1/2 take x = 1/2 and replies yₙ = Fⁿ(x) − 1/2. Each reply lies
strictly between −1/2 and 1/2. Every finite prefix is also compatible
with a sufficiently small negative input by continuity at zero.
No finite prefix can certify the positive answer in this example.

The threshold concerns the unit range, this update and worst-case
readout noise. Process noise, limits on internal precision and physical
costs are outside this model. The update already assumes discrete steps.
It illustrates how a decision event can depend on signal strength.

Run `sh atlas/check-moment-commit.sh` from the repository root.
