# Can the reader itself run reversibly?

A 28-slot wire is observed at every update. The reader has to say when
the row changes and, at the agreed later instant, report how long a full
row persisted. The [previous reader](WIRE_FLAG.md) took an already
filtered stream of changes.

**One ordinary bit can do both jobs directly on the raw rows.** Require
every memory update to be reversible for each observed input and the
answer changes. With a common start, no amount of finite memory
suffices on those rows alone. In the fixed sampling model, exactly 27
additional positions of the 56-step cycle make both answers available.

There is a second way to get the one-bit behaviour. Couple the wire to
a bit that already agrees with its recent history and let the broader
wire state control the bit. The combined motion can be invertible on
every state. It preserves that agreement forever. **It also preserves
a preparation error forever.**

## A reader without a separate change detector

The post-write wire presents a periodic binary word of length 2N. At
least one bit is zero and opposite bits cannot both be zero. The ordered
row has k adjacent bits, N ≤ k ≤ 2N−2. Set L = 2N−k. At each update the
row slides forward one position. The observer receives the row without
a timestamp or a numerical update index.

Start with the flag clear. Process the row using the old flag to choose
the outputs before changing the flag.

1. A non-full row always signals a change. A full row signals a change
   only when the flag is clear.
2. A full row sets the flag. Repeated full rows keep it set.
3. When the flag is set and position k−L is zero, report the number
   of trailing ones and clear the flag. Positions start at zero.
4. Otherwise leave the flag unchanged and issue no wait report.

Only a full row can repeat. The first vacancy entering from the right
after a full run reaches the trigger exactly L updates later. The flag
therefore records whether any of the last L rows was full. A new full
run cannot begin before the previous vacancy passes that trigger.

The change signal is correct from the second sample. The wait output
is correct after L updates, even if observation began inside a pause.
A reported zero means the full row changed immediately. No report means
there is no wait due. The update order and the delivery of raw rows are
assumed. The observer needs no separate device to count silent steps.

## Flip the bit and wait

An isolated error in the ordinary latch disappears within **k raw
updates**, and that bound is exact. If the trigger sees a vacancy
during those updates it clears both possible initial flags. Otherwise
the trigger has seen k consecutive ones. Those same bits form a full
row starting at offset k−L within the interval, which sets both flags.
Once the flags agree they take identical steps thereafter.

To attain the bound, call the trigger position q = k−L. Number raw
bits from the beginning of the first row, wrapping modulo 2N. Put a
vacancy at q+k−1. For q > 0 also put one at q−1. The two vacancies
then differ by k > N and are legal. Every earlier row contains a
vacancy away from the trigger. The kth row puts a vacancy on it.

In 1,080 simulated disturbances on actual relay trajectories, we flipped
the bit at every phase of three input patterns for each wire length.
The reversible extension described below kept the bit wrong for all
two laps checked. The ordinary latch recovered at the following times.

| Positions observed | Longest observed recovery in raw updates |
| --- | --- |
| 20 | 20 |
| 28 | 28 |
| 36 | 36 |
| 44 | 44 |
| 52 | 52 |

The bound concerns agreement of the two internal states after the kth
update. A report issued using the old bit on that update may still be
wrong. This comparison holds the wire fixed and disturbs only the flag.

## Where a reversible reader runs into trouble

Take the four-slot case. The last four bits of each cycle are the
current row. In both examples the reader sees `0111`.

| Underlying cycle | Previous row | Required answer now |
| --- | --- | --- |
| `11110111` | `1011` | Report 3 hidden updates |
| `10110111` | `1011` | No report |

In the first cycle the first four positions form a full view and the
next position is empty. In the second, an additional zero prevents
that full view. The latch distinguishes the histories by retaining a
difference from earlier rows.

Now give a reader any finite set of M memory states, the same starting
state for every wire and phase, and a permutation of those states for
each observation. Readouts may use the current observation and the
memory state. The input evolves independently. The reader has no
external tape, fresh bits, reset signal or supplied phase.

Over a whole cycle the memory update is a product of permutations.
Within M cycles it returns to its starting state at the same input
phase. An incorrect initial answer recurs at least once in every block
of M cycles at that phase. A warm-up of any finite length cannot make
the error disappear.

Consequently **eventual exact tracking is possible if and only if the
target is a function of the instantaneous observations**. The reverse
direction uses a one-state reader. This result concerns exact,
indefinite tracking on periodic inputs. It leaves room for finite
missions, approximate performance and correlated starts.

## Which additional positions are necessary?

Index the two-lap word from zero, with the current row at positions
L through 2N−1. An extra tap reads one chosen bit at a fixed offset in
the omitted segment 0 through L−1. The amplitudes, sampling geometry
and admissible words stay fixed. Access to these offsets may require
extra hardware or storage. They are positions in the cyclic signal.

| Task | Extra positions required |
| --- | --- |
| Detect a change | L−1 |
| Report a wait, including whether one is due | Every omitted position except k−N, if that position was omitted |
| Both tasks | The union of the two sets |

A wait is due exactly when positions 0 through k−1 are all occupied
and position k is vacant. The current row already includes position k.
If it is vacant, position k−N must be full by the opposite-pair rule.
Every other omitted bit is necessary. Compare a single vacancy at k
with an added vacancy at the missing position. The current row stays
the same and the report disappears.

For the change bit, compare a single vacancy at position 0 with
vacancies at 0 and L−1. Only the latter changes the present full row
from its predecessor. In the small case N = 3, k = 4, the wait only
needs position 0, while detecting changes also needs position 1.

For k = N the joint reader needs N−1 extra positions. This is a
lower bound for **fixed individual bit taps**. A device allowed to
compute and pass an arbitrary function of hidden bits has a different
observation budget.

## Preserve a relationship or acquire it

The ordinary latch can send two possible flag values to the same new
value. Instead consider a controller that toggles the flag on a new
full row and toggles it back when a report is due. It obtains those
decisions from the fixed positions above. On all other updates it
leaves the bit alone. To invert the coupled system, rotate the wire
back and apply the same toggle again.

Initialise the bit to say whether any of the preceding L rows was
full. From then on the current row and bit give the correct local
answers at every update. Start with the opposite bit and the bit
stays opposite. The two possibilities remain distinct throughout.

There is an exact cost even with correct preparation. A permutation
of one bit is either identity or negation. Its required action on the
correct bit determines which permutation to choose. Together with
the present row that choice reveals both required outputs. Maintaining
this particular history bit reversibly therefore requires exactly the
same extra positions as computing both outputs directly.

This separates maintaining an existing correlation from acquiring it.
The model accounts for logical state and observation access. It assigns
no energy cost to resetting a flag and establishes no thermodynamic
arrow or origin for the underlying updates.

[Add a reversible register](REPAIR_ARCHIVE.md) and the flag can
recover immediately while the register remembers the disturbance.
When the register is just large enough, its capacity predicts the
first visible return of an isolated error.

## Verification

* [WireRaw.lean](WireRaw.lean) proves the flag invariant, change
  detection, raw output timing and correspondence with the event reader.
* [WireRepair.lean](WireRepair.lean) proves the sharp k-update
  synchronisation bound for every allowed width.
* [WireReversible.lean](WireReversible.lean) composes input-dependent
  permutations over a lap and uses [BlankOrbit](BlankOrbit.lean) for
  recurrent errors and the instantaneous-readout criterion.
* [WirePorts.lean](WirePorts.lean) proves necessary and sufficient tap
  sets for the change bit, the wait report and the joint output.
* [WireLift.lean](WireLift.lean) constructs the reversible extension,
  proves preservation of agreement and disagreement, and derives the
  tap requirement for reversible maintenance of the flag.
* [Python](wire_reversible.py) and [tests](test_wire_reversible.py)
  check the raw reader against actual waits, group all words through
  five slots by every subset of taps, and run the extension forward
  and backward on both flag values.

```sh
sh atlas/check-wire-raw.sh
sh atlas/check-wire-repair.sh
sh atlas/check-wire-reversible.sh
sh atlas/check-wire-ports.sh
sh atlas/check-wire-lift.sh
sh atlas/check-tests.sh -p 'test_wire_*.py'
```
