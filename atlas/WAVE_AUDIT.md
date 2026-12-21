# Which clock properties survive a change of preparation?

The most useful comparison in this series is a one-bit intervention.
Keep the same reversible update and every barrier in the same place.
Change only the newer register at site 3 from zero to one at the start.
The chamber between sites 1 and 4 now records parity. The Lean theorem
[WaveHalf.comparison](WaveHalf.lean) checks both preparations using
the same full-line registers, window topology and update law.

| Question | Blank interiors | One edited bit |
|---|---|---|
| First nontrivial chamber period | 3 | 4 |
| Can a finite prefix determine parity of the start? | No, even given the entire future | Yes, from sites 2 and 3 |
| Does the update have a continuous square root on its orbit closure? | Yes | No |

This tests sensitivity to preparation. One flipped bit in this specific
state suffices. It says nothing about typical perturbations or noise rates.

## What the intervention does

In each row below, read site 2 then site 3. The full line evolves, but
the two fixed boundary sites let us compute the interior exactly.

| Update | Older pair | Newer pair | XOR of older pair |
|---|---|---|---|
| 0 | 00 | 01 | 0 |
| 1 | 01 | 00 | 1 |
| 2 | 00 | 10 | 0 |
| 3 | 10 | 00 | 1 |
| 4 | 00 | 01 | 0 |

[WavePerturbation.lean](WavePerturbation.lean) derives the table from the
pinned wave update. A square root F would commute with the update. The
change in the parity bit caused by F would then be constant along the
orbit. Locality extends this statement to the image of the starting
state under F, since every finite prefix there occurs on the orbit.
Applying F twice must change parity by zero modulo two. The update flips it.

## The comparison uses one definition

A state belongs to the orbit closure when each finite window centred
at zero appears in some forward iterate of the chosen preparation.
A continuous half-step maps this closure into itself. At each state,
each finite output window must be determined by some finite input
window. Applying the map twice must equal the update on the whole line.
Changing the preparation changes the orbit closure. Neither claim
concerns a square root on the space of all initial conditions.

For the blank wave, the proof constructs the map directly on registers.
To compute site i, take k = max(i, 0) and advance by (P + 1)/2 updates,
where P is the odd period of the prefix through (k + 1)². A deeper
prefix gives a compatible shift modulo P. Finite propagation gives
continuity, and twice the shift equals one update modulo P. There
is no claim of a fixed observation radius independent of the site.

For both preparations the sites left of zero stay fixed, including
at every limit state. Theorems sameClosure and sameRoot justify using
prefixes in the intermediate proofs. The final comparison uses finite
two-sided windows. This closes the representation gap in the earlier
comparison without needing an abstract conjugacy theorem.

## Prior art and scope

Coven and Yassawi's [Embedding odometers in cellular automata](https://arxiv.org/pdf/0908.0477)
already constructs arbitrary odometers using reflecting walls, including
a treatment of odd periods in the proof of Theorem 1. Their gliders differ from this
binary second-order rule. A wall construction with odometer dynamics
is established mathematics.

The [clock classification](ODD_SPECTRUM.md) and [root calculation](ODD_ROOTS.md)
are natural consequences of the odd inverse system. The Chinese remainder
argument in [OddTrace](ODD_TRACE.md) is elementary. In particular the odd
prime spectrum is supplied by the preparation and the local recurrence.

The [suspension](ODD_SUSPENSION.md) has the familiar solenoid structure.
At successive depths the circle bonding map multiplies by the ratio of
the two periods. The introduction of Conner, Meilstrup and Repovš,
[The Geometry and Fundamental Groups of Solenoid Complements](https://arxiv.org/pdf/1212.0128),
reviews the classical uncountable family of dense path components.
[OddPaths](ODD_PATHS.md) and [OddFibres](ODD_FIBRES.md) give direct
formal proofs and an explicit encoding in this example. Counting phase
coordinates does not establish high topological dimension. No priority
claim is made for this example or the intervention.

## Reproduction

From the private repository root, run the following with a local
highdimensional checkout containing df1ba57b8 and the cloud-lean helper.

    atlas/check-wave-half.sh
    atlas/check-odd-roots.sh
    atlas/check-wave-perturbation.sh

These checks read pinned wave sources from Git and audit the named
theorems separately from the default Lake build. They use the installed
worker Mathlib environment. The dependency environment is not pinned
by these scripts. The experiment is a mathematical sensitivity test,
with no empirical prediction for a physical system.

[Generalisation to arbitrarily distant wall-adjacent edits](EDGE_WAVE.md)
