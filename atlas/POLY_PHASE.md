# How many half-turns can k readings hide?

Record all n cosines of independent unit phases. Add k continuous real
outputs of the full configuration, with 0 ≤ k < n. Some pair with identical
records is a half-turn apart on at least n−k coordinates simultaneously.
The guarantee is exact. Reading the first k sines fixes those k phases.

For example, 24 additional readings on 1,024 phases leave at least 1,000
possible simultaneous reversals in a single indistinguishable pair.
This is a worst-case existence statement. The pair can depend on the
measurement. The result gives no probability of encountering such a pair.

## A polynomial construction

Use the coefficients of a nonzero real polynomial P of degree at most k
as a direction in punctured real (k+1)-space. Sample P at 0 through n−1.
Let r be the (k+1)st smallest absolute sample, counting ties. Equivalently,
take the minimum over all subsets of more than k indices of the maximum
absolute sample in that subset. This formula makes continuity immediate.
The root bound gives r > 0.

Divide each sample by r, clip it to [−1,1], and multiply by π/2 to obtain
a phase angle. Negating the polynomial negates all angles and preserves
all cosines. At least n−k angles are ±π/2, so their phases reverse exactly.
Apply Borsuk–Ulam to the k readings composed with this continuous family,
restricted to the coefficient unit sphere. At some antipodal pair the
additional readings also agree.

## Formal scope

[FullPhase.lean](FullPhase.lean) proves the exact guarantee for 0 ≤ k ≤ n.
For every continuous observer, some matching pair reverses at least m
coordinates if and only if m ≤ n−k. At k = n only the trivial guarantee
remains, and the pair need not be distinct.

[PolyPhase.lean](PolyPhase.lean) isolates the polynomial construction
and [FullPhase.lean](FullPhase.lean) discharges its antipodal premise
using Mario Ullrich’s [Lean-ContMeasurements](https://github.com/mario-ullrich/Lean-ContMeasurements/tree/d56282b3a994a2564cb509203e277fba822cfd89/BasicResults).
The proof extends a measurement on nonzero vectors by zero at the origin
and subtracts its value at the opposite point. This odd difference needs
continuity only on the unit sphere, where the extension agrees with the
original measurement. The origin introduces no continuity assumption.

Run `sh atlas/check-full-phase.sh` for the complete proof. The script
fetches three pinned Apache-2.0 Lean sources, checks their SHA-256 hashes
and assembles the module bodies under Mathlib for cloud-lean. It audits
the final theorems for nonstandard axioms. Run
`sh atlas/check-tests.sh -p test_poly_phase.py` for construction tests.

The k outputs must be jointly continuous as functions of the initial
phases. An adaptive choice can violate this even when each individual
sensor is continuous once selected. See [the feedback example](PHASE_FEEDBACK.md).
No priority claim is made for this application.
