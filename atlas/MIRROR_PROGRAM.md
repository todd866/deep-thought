# A memory clock and the direction of its records

A clock can mark regular intervals without telling an observer which
way a recording is playing. An invertible update can also produce a
visible sequence such as A, B, C, A whose reverse is absent from the
prepared runs. This note counts the internal states needed to reconcile
that directed program with a symmetry of the full device.

## Exact state cost

Use the [finite store](PORT_TOUR.md) with message set A, an injective
update F and one designated blank preparation for each message. Each
message stays visible for N ≥ 1 updates. After N+1 updates the device
must reach the designated preparation for the next message P(a), with
P a permutation. Require an involution R on the full state space with

    F R F = R,       display(Rx) = display(x).

The first equation reverses a step. The second fixes the displayed
labels. R need not preserve the designated preparations. A display
that itself transforms under reversal would pose a different question.

Let m be the number of messages and h the number satisfying P²(a) ≠ a.
The smallest possible state count is exactly

    (m + h)(N+1).

| Program | Ordinary minimum | With display-preserving reversal |
|---|---:|---:|
| One bit flipped each block | 2(N+1) | 2(N+1) |
| Three messages cycled | 3(N+1) | 6(N+1) |
| A three-cycle and a two-cycle | 5(N+1) | 8(N+1) |

For the lower bound, suppose the mirror of a displaying state overlaps
a designated run. The labels must match. One block later, the run shows
P(a) while the reflected history shows its predecessor. They can agree
only if P²(a) = a. Overlap at a blank would imply overlap at adjacent
displaying states. Injectivity then charges every phase of every message
on longer cycles a distinct extra state.

For attainment, give just those cycles a second copy running backwards.
Reflect visible phase i to N+1−i, swapping copies when available. A
blank belongs to a boundary, so its reflected message is advanced once
after exchanging copies. Theorems price and sharp in
[MirrorProgram.lean](MirrorProgram.lean) check both directions.

## What can an observer infer?

Within a designated run, sample the first visible value in successive
blocks. If P²(a) ≠ a, the ordered pair (a,P(a)) is possible and the
reversed pair is impossible among those runs. The other copy allows
the reversed order. Seeing a direction therefore depends on which
states are prepared and what the observer knows about the program.

More generally, take any finite reversible device with the stated
mirror and a stationary probability μ. For a window W(x) of n+1
display samples and any real score f, Lean proves

    E[f(W)] − E[f(reverse W)] = Σₓ (μ(x) − μ(Rx)) f(W(x)).

The pairing x ↦ R(Fⁿx) reverses the whole record. If μ is mirror
symmetric, even a classifier using every sample has no advantage over
chance at distinguishing forward from reversed records with equal priors.
Asymmetry in μ is necessary in this setting and may remain invisible.
For example the uniform distribution on the designated three-cycle
alone is stationary and has a preferred order. Uniform weight across
both copies removes the preference.

The state cost counts internal configurations. It gives no heat cost,
entropy production or cosmological arrow. Discrete succession is assumed.

## Checks

Run atlas/check-mirror-program.sh for 17 Lean theorems. Run python3 -B
-m unittest atlas.test_mirror_program for all permutations of one to five
labels and N from one to four. These tests check 612 devices, including
whole-record reversal counts, and compare three preparations of a cycle.
