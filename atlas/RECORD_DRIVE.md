# A network can protect a record without advancing it

Four cells each hold a residue modulo eight. Start at zero and advance
every cell by one per step. Between readings allow any finite sequence
of disturbances. Each adds the same arbitrary residue to both endpoints
of a link. The reader sees all four cells at each step. It must output
the phase modulo eight immediately, for every allowed history.

| Three links on the same cells | Protected values | Phases visited by the protected record | Minimum reader states |
| --- | ---: | ---: | ---: |
| Chain | 8 | 1 | 8 |
| Star | 8 | 4 | 2 |

In the chain the alternating sum changes by 1−1+1−1 = 0. Every
advance can be cancelled by shifting the two outer links by −1.
In the star the three leaves minus the centre advance by two. The
protected reading runs through 0, 2, 4, 6 and repeats. A single
extra bit counts alternating laps. Lean proves both optima, including
the lower bounds against readers with access to all cell values.

## From a conserved record to a computational resource

Let C be an additive label whose equality classes are exactly the sets
connected by finite disturbance sequences. The [network classification](RECORD_RING.md)
gives a signed sum for two-colourable connected graphs. When two colours
do not suffice, cyclic cells retain total parity for an even alphabet
and only a constant for an odd one. The new proof converts those
invariants into exact reachability statements.

For a fixed drive vector v, the record at step t is t times C(v).
Write D for the additive order of C(v), the first positive return of
the projected drive to zero. The full network provides exactly the
same guaranteed ability to generate a prescribed output stream as a
clock exposing t modulo D, at every finite controller size.

* To attain the guarantee, read C and decode a phase on its orbit.
* For necessity, the disturbance sequence can force the full state
  to be (t modulo D) times v. At wraparound the difference D times v
  has zero label and can therefore be cancelled by allowed moves.
  The reader must also work on this particular history.

For a prescribed output with shortest transient T and least eventual
period P, the [block memory result](BLOCK_MEMORY.md) now gives the
exact number of internal states, ceil(T/D) + P/gcd(P,D). This covers
arbitrary prescribed output symbols, including a sequence of commands.
The readout function, access to all cells and transition table are free.
The controller starts in one fixed state across all histories.

## Scope

The model presupposes a sequence of steps, aligned preparation and
a fixed drive. It derives what survives as a readable clock under those
conditions. It does not derive elapsed physical time or the cost of the
drive. Restricting disturbances or asking only for typical accuracy
can make additional details useful. The capacity of the protected
record counts possible preparations. Only its driven orbit is visited
from the specified zero preparation.

[Lean](RecordDrive.lean) · [Axiom check](check-record-drive.sh) · [Independent orbit tests](test_record_drive.py)
