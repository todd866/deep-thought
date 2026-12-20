# When one final measurement can replace an adaptive record

Consider a hierarchy with two possible hidden states. At each level a
fresh binary reading is correct with probability p under either state,
where 1/2 < p < 1. Write R = p/(1−p), the likelihood ratio supplied
by a matching sign. Reading and descending one level each cost one
action. A controller can also use a weaker sign, stop early, and
randomise its output.

**One last reading can reproduce every finite output distribution of
every adaptive controller, from every start and for every budget that
fits within the remaining levels, exactly when each level satisfies**

    R(next) ≥ R(current)².

Here a budget of B actions means B−1 descents and one last reading.
A decoder can use independent randomness. The equality concerns the
output law conditional on either hidden state. It does not recover a
particular past or reproduce the times at which intermediate decisions
were made. For a finite budget, the output can include the whole
finite transcript.

## Why local tests suffice

An early reading multiplies the largest possible likelihood ratio
by at most the current R. If the remaining actions could reach odds
R′ with a last reading, this gives a product at most R′² because the
odds are nondecreasing. One more descent provides at least that much.
Adding the probabilities of branches preserves the bound. The
[finite decoder criterion](BIAS_EDGE.md) turns it into an exact
simulation. Conversely, if a single step fails, reporting whether
two early signs are both positive already violates the bound.

## A limit on indefinite improvement

Starting at 75% accuracy gives R = 3. The minimum accuracies required
at successive levels are 90%, 81/82 and 6561/6562. After n moves the
odds must be at least R₀^(2ⁿ). Any fixed positive floor on error
therefore rules out the property across all depths of one infinite
hierarchy. This conclusion requires the guarantee from every start.

The [complete tree](FULL_DEPTH.md) is a family of finite models.
Its root accuracy approaches 50% as depth increases. It does not
extend a fixed first sensor indefinitely. The distinction matters
when extrapolating from finite models to an infinite substrate.

[Lean](Ladder.lean) formalises the test for arbitrary finite outputs.
Run `sh atlas/check-ladder.sh` and `sh atlas/check-tests.sh -p test_ladder.py`.
