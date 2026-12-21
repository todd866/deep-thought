# Exact phase differences without a prescribed input grid

[Lean](PhaseLockGrid.lean) · [Regular-grid classification](HARMONIC_TOWER.md)

Take qᵈ configurations of d circular readings, q ≥ 2. No distribution
or generative law is assumed. Require that every pair differs by at least
1/q turn in some coordinate. This saturates the bound obtained by dividing
each circle into q equal arcs.

**Every pair has a coordinate with a nonzero difference that is an exact
multiple of 1/q turn.** The coordinate can vary between pairs. After
rescaling by q, this is the periodic form of
[Keller’s condition for cube tilings](https://link.springer.com/article/10.1007/s00454-012-9438-0).
The corresponding half-open boxes have disjoint interiors and fill the
torus. The result is established mathematics. This file supplies a direct
Lean proof and applies it to harmonic sensors.

## Why full capacity forces the condition

If a pair is closer than 1/q in every coordinate except k, shift the
partitions in those other coordinates to put the pair in common bins.
All boxes are occupied exactly once. Holding the other bins fixed gives
q points separated by at least 1/q in coordinate k. Those readings are
equally spaced.

Consequently, in one coordinate we can translate each class of readings
equal modulo 1/q as a group. Pairs relying exclusively on that coordinate
belong to the same class and retain their separation. All other pairs
retain a distinguishing coordinate elsewhere. Repeat this operation for
each coordinate. If a pair had no exact nonzero difference of the required
kind, it could be merged into a single point, contradicting separation.

## Consequence for a single generator

For readings hⱼ x modulo one, every input difference Δ is killed modulo
one by q hⱼ for some j with hⱼ Δ nonzero. If M is the least common
multiple of the positive harmonic orders, all inputs therefore lie on
one rotated grid of qM positions. Many positions may be unused. There
is no requirement that the qᵈ occupied positions be uniformly spaced.

For q = 2 and orders 1 and 4, compare two sets of input phases.

| Input phases in turns | Worst pair separation in the better of the two readings |
| --- | --- |
| 0, 1/4, 1/2, 3/4 | 1/4 |
| 0, 1/8, 1/2, 5/8 | 1/2 |

The fourth harmonic is constant on the regular set. On the uneven set,
it distinguishes the two pairs offset by 1/8, while the fundamental
distinguishes the two members of each pair. Lean checks both the success
and the failure at the half-turn target. The same success mechanism
works with any positive even order m by replacing 1/8 with 1/(2m).

This separates a constraint on harmonic orders for a prescribed grid
from a constraint on relative phases for freely chosen inputs. It says
nothing about how oscillators would dynamically select these states.

Run `atlas/check-phase-lock-grid.sh` for nine public statements and the axiom audit.
