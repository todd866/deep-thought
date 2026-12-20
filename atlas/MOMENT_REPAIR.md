# When can the same reader survive rewiring?

Each positive site reports a common scalar x plus an error. Each negative site
reports −x plus an error. For E > 0 surviving cross-links, average the half
differences (aᵢ − bⱼ)/2 across those links. Equivalently, give each site its
fraction of the incident links on its side, then halve the difference of the
two weighted means. Isolated sites receive zero weight.

[MomentRepair.lean](MomentRepair.lean) proves the following.

* If neighbouring errors differ by at most d, the estimate misses by at most d/2.
* If the sum of squared error differences over all links is at most B,
  the estimate misses by at most √(B/E)/2. Same-side links may be arbitrary.
  Completing the square gives the exact residual increase for moving the
  candidate x away from the estimate, namely 4E times the squared displacement.
* Among all deterministic functions of the readings, even nonlinear ones,
  this is the unique reader achieving the squared guarantee simultaneously
  for every possible signal and budget. A reader given a single fixed
  budget is outside this uniqueness claim.
* Two wirings admit a common such reader exactly when each labelled site's
  fraction of links on its side is unchanged. This follows by testing one
  nonzero reading at a time. The two networks may have different budgets
  for the same precision.

For sharpness, all-zero readings can arise from either signal ±s with
opposite constant errors in the two groups. Both possibilities cost 4Es²
and have maximum cross-link discrepancy 2s. Any single answer misses at
least one by s.

## Example

A complete two-by-two network and either perfect matching share the same
reader. The two matchings can have no links in common. Lose just one link
from the complete network, however, and the surviving degrees become 2 and 1
on each side. The correct weights become 2/3 and 1/3. With a fixed squared
budget the error bound worsens by √(4/3). Retuning achieves the surviving
network's optimum. It cannot restore the lost precision.

## Relation to oscillator memory

In the nine-fourths source at f880ac0dc, ReaderSymmetry.all_labels gives
different initial phase configurations with identical pairwise transcripts
for a finite shared probe list and arbitrary alternative final labels,
conditional on one labelled run. Here the equivalence is between wirings
that implement the same optimal reader. Neither result establishes that a
controller can write a chosen hidden state. A separate test would start
from the same state, vary the control history, then use a common future
probe to distinguish the retained effects.

Run `sh atlas/check-moment-repair.sh` for Lean and the axiom audit.
