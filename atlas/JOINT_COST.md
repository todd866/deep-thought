# When to spend a measurement

Give a controller B actions in a complete tree of D levels, with
1 ≤ B ≤ D. Start at level one with two known states differing in the
root sign. Moving down one level costs one action. A fresh binary
reading also costs one action. A final decision is free.

**Every adaptive binary decision can be reproduced by moving B−1
times, reading once and randomising the decision.** The reproduction
matches both conditional output probabilities, so the same replacement
works for any prior and any loss on the two decisions.

With equal priors, just following the last sign gives optimal accuracy

    1/2 + (2^B − 1)/2^(D+1).

For D = 10, even nine actions cannot reach 75%. Ten suffice for 99.951%.
The controller can stop early and can choose its next action separately
on every branch. The budget is a hard cap on each branch.

## Why it works

The [geometric bound](DEPTH_FRONTIER.md) caps bias at level m by
s(m) = (2^m−1)/2^D. The leftmost path attains this value. The abstract
controller is allowed every weaker bias too. The advantage of descending
is that s(m+1) exceeds twice s(m).

For any binary output event let P and Q be its probabilities under the
two states. With S = s(B), induction gives (1−S)P ≤ (1+S)Q and the
reverse with P,Q interchanged. The same holds for the complementary
event. These four inequalities make the following decoder valid.

After a positive sign, output true with probability
((1+S)P−(1−S)Q)/(2S). After a negative sign interchange P and Q.
Both probabilities lie in [0,1]. Substitution recovers P and Q exactly.

[Lean](JointCost.lean) verifies the event bound, the decoder and the
late strategy. [Exact tests](test_joint_cost.py) compare optimal decisions
for three priors through depth six. At depth three with five actions,
repeated deep readings beat a single one. The depth restriction matters.

The result concerns a binary decision, fresh symmetric noise, equal
action prices and a known pair. It does not reproduce the internal
trajectory or assign physical energy costs to the actions.

Run `sh atlas/check-joint-cost.sh` and
`sh atlas/check-tests.sh -p test_joint_cost.py`.
