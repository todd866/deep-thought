# Writing a hidden phase to an initially blank display

A prepared pair of configurations can differ only in their relative phase.
Can that phase bias a visible record without a scheduled switch between
writing and storage? Here one fixed random update does both. The register
starts blank for either phase. A blank reading counts as a fair guess.

## Input and reversible update

Use the [hidden clock](HIDDEN_TICKS.md) at preparation age t. The two
words i,j are distinct and their joint signal is x = 2 Re ρᵢⱼ. For the
balanced pair, x = exp(−gt) cos(ωt). An observer missing a coordinate
where the words differ has the same local expectation as at t = 0.
For complementary words this covers every proper subset. The clock is
prepared before the walk. Free phase rotation during the walk is excluded.

Use the mirrored b-ary trees of [BranchStore](BRANCH_STORE.md), b ≥ 2,
L ≥ 2. Realize the two level-one basis vectors as

    |+,1⟩ = (|i⟩ + |j⟩)/√2 ⊗ |blank⟩
    |−,1⟩ = (|i⟩ − |j⟩)/√2 ⊗ |blank⟩.

The common centre also has a blank display, with an orthogonal internal
state. Each deeper vertex has a distinct internal label and its branch
sign on the display. Extend by the identity outside these basis states.
This assumes joint access to both words. The amplitudes in the pair
basis are coordinates, so no projective measurement selects the input.

At each step choose one of b+1 edge colours independently and uniformly.
Swap the two basis vectors along every edge of that colour. Unmatched
vertices stay put. All swaps are involutions. Each history is reversible
if retained and before a destructive readout. Averaging over unobserved
histories is a different operation. There is no separate write instruction.

## Quantitative transfer

Let dₙ be the expected display from the positive entrance, counting blank
as zero. Opposite signs give opposite expectations even after crossings.
The populations of the level-one vectors are (1±x)/2, so the expected
display is x dₙ. No other phase information contributes to this reading.

Write mₙ for the original walk's sign when level one also counted as a
record. With M = 1 + b + … + b^(L−1) states per side and D = (b+1)M,

    d₀ = 0,     d₁ = b/(b+1),
    b/(b+1) mₙ ≤ dₙ₊₁ ≤ mₙ₊₁ ≤ D/(n+2).

The lower bound follows because one update of the blank display has
expected positive value at least b/(b+1) from every positive level.
Subsequent updates preserve order. By the earlier retention bound,
for 2n ≤ D the display after n+1 steps retains at least |x|/6 in absolute
expectation. For input signs x = ±1 the guaranteed accuracy is at least
7/12. Depth one never writes. Every finite tree eventually loses the
signal in the averaged display.

For a binary tree the first update writes correctly with probability
2/3 on a definite sign, otherwise remaining blank. At depth 12 the
radial recurrence gives 69.50% accuracy after 6,143 updates including
fair guesses for blanks. This is a single read at that horizon. It
does not imply that the display stayed fixed through intervening steps.

## Verification boundary

[Lean](BlankBranch.lean) checks the signed recurrence, its bounds, the
pair weight identity and the combined local invisibility and transfer
statement. It separately proves that diagonal observations after repeated
random permutations agree with the corresponding backward update for
any finite density matrix. Identifying that update with the radial tree
by counting edge colours and realizing the pointer basis are paper steps.

Run atlas/check-blank-branch.sh for 14 theorems and python3 -B -m unittest
atlas.test_blank_branch for explicit walks, the depth-one control and a
coherent amplitude check over every colour history through five steps at
binary depth three. That check reverses each history before measurement.

The mechanism requires a prepared pair, joint swaps, fresh random choices
and an update order. It establishes neither a local implementation of
the joint interaction nor the origin of the clock that orders updates.
