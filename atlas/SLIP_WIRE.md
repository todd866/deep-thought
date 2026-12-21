# A shared reference changes what the detector can learn

The [alternating readout](SLIP_DUPLEX.md) recovered 2N bits in 2N ticks
from a cleared wire. With an unknown initial wire and no other evidence,
every prepared rotor state is compatible with every first-pass record.
A common reference across runs changes what is accessible.

## Exact ambiguity

In [SlipWire.lean](SlipWire.lean), transit follows each wire bit to the
detector. In the first 2N ticks it visits initial positions 1 through 2N
once each. Position zero does not enter the record. The detector record
is the cleared-wire response plus that ordered initial pattern, bitwise
modulo two. The rotor dynamics do not depend on the wire.

Allow an arbitrary nonempty set S of initial patterns, with every pattern
allowed for every rotor preparation. For each record, alternatives
constructs a bijection between S and compatible preparations. For every
nonempty batch of records, common_reference gives the same bijection
with compatible tuples of preparations if the pattern is common to all
runs. No independence within a pattern is required. The counts below
refer to possibilities, without a probability assumption.

| Experiment with 100 rotors | Compatible preparations or tuples |
|---|---:|
| One record, known initial pattern | 1 |
| One record, 20 free wire bits, others known | 2^20 |
| One record, 200 free wire bits | 2^200 |
| Ten records, independent unrestricted starting patterns | 2^2000 |
| Ten records, one common unrestricted starting pattern | 2^200 |
| Same ten with one known preparation as a reference | 1 |

If the unrestricted wire pattern is independent and uniform, each
single record is uniform for every preparation, hence conveys zero
information about it. Under a shared pattern, the difference between
two recorded words gives exactly the difference between their cleared
responses. The anchor theorem recovers any other preparation given a
reference record and its known preparation. The comparison assumes the
same starting pattern, not consecutive runs on a freely evolving wire.

## Calibration without clearing

Hold the rotors fixed and disable the taps. Rotate the wire once for
2N+1 ticks and retain the first 2N detector bits. This restores the
initial wire before the active pass. Subtract the reference from the
active readings to recover the full preparation. The side_budget proof
shows that when S has 2^k members, any extra fixed binary record that
resolves all possibilities for a given active record needs at least k
bits. The passive pass attains that information bound for unrestricted
patterns. Its duration is additional. No inference about energy cost
or thermodynamic irreversibility follows from a logical permutation.

Run atlas/check-slip-wire.sh and python3 -B -m unittest atlas/test_slip_wire.py.
The checks enumerate every initial wire including position zero through
N=3, correlated patterns with duplicated pairs, a two-run batch at N=2,
and decoding after calibration at N=20.
