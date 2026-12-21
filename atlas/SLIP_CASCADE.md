# One boundary pulse exposes an arbitrary number of hidden directions

A chain of N reversible rotors has two possible directions for each
observed starting height in the prepared family. Record every rotor's
height, starting before the first update. For a given observed history
the exact number of compatible initial configurations is

| Updates k | Ordinary boundary | One pulse at the first update |
|---|---:|---:|
| 0 | 2^N | 2^N |
| k | 2^N | 2^max(N−k, 0) |
| N or more | 2^N | 1 |

[SlipCascade.count_histories](SlipCascade.lean) holds for every finite
chain. The same unperturbed alternatives agree for every observation
length (never_learns). After the pulse N updates suffice to determine
the initial configuration uniquely (recovers). For a uniform prior on
the initial alternatives each step up to N reveals one bit. The pulse
selects the dynamics. The information comes from subsequent observations.

## Local reversible dynamics

Each phase is an integer modulo 14. Its height is the shorter distance
to zero round the cycle. Begin with heights 2 or 5, allowing phases
2, 12, 5 and 9. Even and odd indices move on alternate updates, starting
with even. A moving rotor advances seven positions if its left neighbour
has height 2 or 5 and one position otherwise. The first rotor normally
advances seven. The intervention replaces just its first advance by one.
Every control site is stationary for that update. Subtracting the same
advance gives the inverse even for unprepared configurations.

Seven steps exchange the prepared heights while concealing direction.
One step takes either orientation outside the prepared heights. This
activates the next site on the next update. The proof needs no assumption
that an activated site stays active. The moving boundary suffices.

## Exact result for general couplings

[SlipCoupled.codes](SlipCoupled.lean) identifies the whole set of compatible
initial states with independent Boolean choices. A site contributes one
choice precisely when it starts away from a turning point and all its
advances are zero or half a period modulo the period. Controls can be
arbitrary functions of stationary sites' observed heights. The update
schedule and laws must be known. An exact observed history fixes each
advance even if it depends on earlier responses.

The theorem enough_frames permits dropping the intermediate observation
between two disjoint groups of moves. Every intermediate coordinate was
observed at one endpoint. By scalar, the exact summed contrast of each
rotor from [the single-rotor construction](SLIP_ROTOR.md) works in place
of height. This requires one reading per rotor, not one for the chain.

These are discrete permutations with a supplied update order. The model
assumes noiseless observations and a designed coupling. It establishes
an observability mechanism, with no claim of energy conservation,
spontaneous organisation, or experimental evidence for a physical medium.

## Checks

Run atlas/check-slip-coupled.sh and atlas/check-slip-cascade.sh.
Run python3 -B -m unittest atlas/test_slip_cascade.py for exhaustive
prepared chains up to six rotors and all 14^4 four-rotor states for
inverse and intermediate-frame checks.
