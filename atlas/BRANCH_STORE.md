# Memory from reversible movement through a branching network

The [phase detector](SINK_CLOCK.md) put its answer in absorbing states.
Here the answer selects one of two mirror-image branches. Every edge
allows a return with exactly the same probability as the outward move.
The sign remains readable for a long but finite time.

## What is retained

Start at the first vertex of the selected branch. Report +1 or −1
according to the current side, or zero at the common centre. For a
binary guess, toss a fair coin at the centre. Write m(n) for the expected
signed reading after n steps starting on the positive side.

Theorem recross in [BranchStore.lean](BranchStore.lean) proves that m(n)
equals the probability of avoiding the centre through step n. The actual
walk can leave the centre and cross sides any number of times. Symmetry
makes its expected sign zero after the first centre visit. If the initial
detector was correct with probability P and subsequent transitions depend
only on the written side, the final accuracy is

    [1 + (2P−1)m(n)] / 2.

This composes two stages. The preparation step is supplied. No feedback
from storage to the detector or physical coupling of their clocks is
assumed. A persistent sign alone cannot report elapsed time.

## A finite resource bound

Let K be the transition matrix within one branch, with exit probability
p > 0 at the entrance r and no other exits. Let positive weights μ obey
detailed balance μᵢKᵢⱼ = μⱼKⱼᵢ. For the survival vector f₀ = 1,
fₙ₊₁ = K fₙ, the exact loss of weighted survival is

    Σᵢ μᵢ [fₙ(i) − fₙ₊₁(i)] = μᵣ p fₙ(r).

Summing and using monotonicity gives the verified bound

    (n+1) m(n) ≤ (Σᵢ μᵢ) / (μᵣ p).

At fixed exit probability the resource is total equilibrium weight
relative to the entrance. For symmetric moves this is simply M, the
number of vertices per side. A two-state test with unequal forward and
backward probabilities exhibits failure of the unweighted bound.

## A family attaining the scale

Each side has one vertex at level 1 and b children per vertex down to
level L. Take integer b ≥ 2. Give every edge probability p = 1/(b+1),
holding with the unused probability. Then M = 1+b+…+b^(L−1), D = M/p.
The radial recurrence averages the parent and b children, counting
missing children at the outer boundary as holds. The centre contributes
zero. Comparing this recurrence to the profile 1−b^(−i) at level i gives

    (1−1/b)(1−1/D)^n ≤ m(n) ≤ D/(n+1).

Lean checks both radial bounds and m(n) ≥ 1/4 for 2n ≤ D. For fixed b,
lifetime at that contrast is exponential in depth and linear in the
number of states per side. The reduction from the graph to the radial
recurrence is by counting neighbours on paper and tested independently.

| Binary depth | States per side | Steps | Accuracy given a perfect write |
|---:|---:|---:|---:|
| 4 | 15 | 22 | 72.14% |
| 8 | 255 | 382 | 69.80% |
| 12 | 4,095 | 6,142 | 69.50% |

These are numerical evaluations of the recurrence at floor(D/2).

## What reversibility means here

The finite walk has uniform equilibrium and symmetric probabilities.
There is also an explicit reversible implementation on paper. Give the
two centre edges different colours from a palette of b+1. At every
internal vertex use the b colours other than its parent edge colour on
its children. Each colour specifies disjoint swaps, fixing unmatched
vertices. Independent uniform colour choices realize the transition law.
Keeping the colour sequence lets an observer undo the swaps in reverse
order. The bound concerns a reader of the branch alone. Generating a
fresh sequence, writing the initial side and erasing histories have no
cost model here. Equilibrium symmetry alone supplies no initial bit.

Run atlas/check-branch-store.sh for 19 Lean theorems. Run python3 -B
-m unittest atlas.test_branch_store for full walks with recrossings,
a deeper radial example and a weighted two-state control.

The swap test checks transition multiplicities and reverses all six-step
colour histories from the positive entrance for b = 2 and 3 at depth 4.
