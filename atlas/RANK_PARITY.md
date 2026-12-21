# Seven bits recover the program but cannot certify the record

Take 128 programs and eight binary positions. Require that flipping any
one position of any valid record always produces an invalid record.
No assumptions about linearity or a designated check position are needed.

Every such code is one of the two parity classes. The explicit even
class has exactly enough room for the [seven-bit phase records](RANK_JOINT.md).
This is a classical parity fact, formalised here to separate three tasks.

* If the missing position is known and the other seven bits are intact,
  there is exactly one valid completion. The program is recoverable.
* If one position is hidden, every observed pattern has both a valid and
  an invalid completion. Validity cannot be certified from that view.
* If all eight positions are observed, any odd number of flips is
  detectable. Every nonzero even number of distinct flips takes a valid
  record to another valid record.

## Why the global relation is forced

Flipping any fixed bit maps the code injectively into its complement.
Thus the code occupies at most half the cube. At equality this injection
is onto, so every flip toggles validity in both directions. Induction
over any set of changed positions gives the parity rule in arbitrary
finite dimension. Taking the all-zero word as the starting point
determines the entire code from its membership alone.

The result concerns corruption after registration. The proof supplies
an equivalence of record sets, without selecting a physical circuit.
A wrong sensor decision before encoding can still yield a valid record.
An unknown error location is different from a known erasure.

[Eleven Lean theorems](RankParity.lean) · Run `atlas/check-rank-parity.sh`.
See `parity`, `hidden`, `protectedRecords` and `uniqueRepair`.
