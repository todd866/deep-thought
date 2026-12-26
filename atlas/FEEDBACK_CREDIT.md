# What can a reversible machine remember about a fresh input?

Consider a two-state switch. Each incoming 1 flips the switch and each
0 leaves it alone. Start it on a fair coin toss independent of the
inputs. Photograph it after a million inputs. For every possible input
sequence the photograph is equally likely to show either state. Yet
compare photos immediately before and after any one input and you can
read that input exactly. A change means 1.

This distinction matters for [autonomous replay](GOAL_REVISE.md).
A machine can respond faithfully to each intervention while its entire
state, inspected at one instant, gives no evidence of the intervention.
The cost of preserving a reference belongs in the description of the
observer.

## A sharp limit for a reader with no reference

At each step a fresh independent fair bit selects one of two
permutations of M internal states. **After** the move a display reads
only the new state and tries to report that bit. The permutations and
display may vary on a schedule fixed in advance. A reader that remembers
earlier observations or can see the input wire gets a different task.
The initial state is independent of future bits. Reversing the physical
update requires knowing the input.

Let p be the initial state distribution. Score +1 for correct and −1
for wrong. At time t write rₜ for the expected score, so a success
probability of 60% gives rₜ = 0.2. Define the unnormalised spread

    G(p) = ∑_{i<j} |pᵢ − pⱼ|.

For every horizon H, with p_H the law after H updates,

    ∑_{t < H} |rₜ| + G(p_H) ≤ G(p) ≤ M − 1.

The absolute value is outside each expectation. Individual runs can
beat the bound by luck. For a uniform start on K of the M states the
exact initial spread is M−K. With eight states starting in one known
state, expected accuracy over 100 rounds is at most 53.5%. Starting
uniformly over all eight yields exactly 50% every round. A machine
with the same number of states can have very different memory capacity
depending on its preparation.

The bound is sharp over arbitrarily long runs for every p. One fixed
pair of permutations and one display suffice after numbering states in
order of decreasing initial probability. The machine can spend the
whole spread in the limit. This does not imply optimality at a given
finite horizon. [Perfect tracking on every word](OVERWRITE.md) is a
stricter requirement with a different state count.

## Where the bound comes from

Write a and b for the state distributions conditional on inputs 0
and 1. Both are permutations of the same p. The next distribution is
q=(a+b)/2. Even the best display has expected score at most the total
variation distance D(a,b) = ½ ∑ᵢ |aᵢ−bᵢ|, attained by displaying the
more likely input at each state. Reversing a display negates its score.

For i different from j, use the triangle inequality crosswise,

    2 |qᵢ−qⱼ| ≤ |aᵢ−bⱼ| + |bᵢ−aⱼ|.

Sum over ordered pairs. Each full cross sum equals 2G(p) because
the two lists are rearrangements. The diagonal contributes zero on
the left and 4D(a,b) on the right. Keeping that diagonal separate
gives G(q)+D(a,b) ≤ G(p). Sum over the run. The ceiling follows from
|pᵢ−pⱼ| ≤ pᵢ+pⱼ for distinct indices.

In particular **any stationary law** q=p forces a=b=p. This includes
a nonuniform stationary law. Even access to the full updated state
gives no advantage on the latest independent fair bit.

## A machine that uses all the spread

Number positions 0 through M−1 in nonincreasing order of probability.
Input 0 swaps (0,1), (2,3), … and input 1 swaps (1,2), (3,4), …
Unpaired endpoints stay put. Display 1 on even positions and 0 on odd
positions. At the next step each site's mass is the average of its
neighbours, using the endpoint itself for a missing neighbour. The
ordering is preserved.

For i < j, the source for i under either permutation lies at or before
the source for j under the other. The crosswise triangle inequality
is therefore an equality. The display also chooses the more likely
input at each site. The resulting expected score is p₀−p_{M−1}, which
is exactly G(p)−G(q). Since G(p) ≤ M²(p₀−p_{M−1}), spread remaining
after H steps is at most (1−1/M²)^H G(p). This rate bound is conservative.

## What changes when the reader can compare two states?

For permutations P₀ and P₁ a decoder of the previous and next state
can recover the input for every start exactly when P₀(i) ≠ P₁(i)
at every state i. The switch above satisfies this. With its initial
state and all subsequent states available, taking adjacent XORs
recovers the whole input word, of any finite length. The record of
snapshots grows with the word. The switch itself still has two states.

There is a separate test for causal response. Hold the starting state
and all subsequent inputs fixed, changing one bit. If the two immediate
successors differ, every common continuation keeps them distinct
because its update is injective. For the switch this difference lasts
forever. Nevertheless every single snapshot has the same law for every
word under a uniform start. A matched replay can expose a dependence
that arbitrarily many unpaired single snapshots fail to expose.

A feedback-independent playback could match a particular run and fail
the matched test. Passing it establishes sensitivity to the input.
The switch already passes. No choice of goals, free will or origin of
physical time follows. The step order and the interventions are supplied.
Biased inputs, fresh blank memory, discarded state and access to previous
observations all change the accounting. G is a measure of the possible
score in this experiment. No conversion to joules is assumed.

## Checks

[Lean proof](FeedbackCredit.lean) and [axiom audit](check-feedback-credit.sh)
cover the bound, stationarity, the flat preparation formula, the
alternating swaps with convergence, the snapshot and intervention laws,
and recovery from the switch's actual trace. In Lean A and B are inverse
permutations pulling back probability masses. The [Python model](feedback_credit.py)
uses forward permutations on states. [Exact tests](test_feedback_credit.py)
compare direct enumeration of words to distributional updates and
include a biased-input control. No priority claim.

[Finite deadlines](REFERENCE_SCHEDULE.md) give an exact optimum when
the reader has to provide its own reference. The [spreading record](RECORD_KNOT.md)
shows how an expanding reference can outgrow every fixed inspection region.
