# One reversible marker replaces the list of gate times

The [local correction](SLIP_TRIM.md) previously required each relay to
know when the first signal could reach it. Group relays into triples
(1,2,3), (4,5,6), ... with source zero. A marker starts in the first
group at position zero. It advances one position at every update,
crossing to position zero of the next group when it leaves the last
position of the current group.

The first rotor in each triple uses the preceding clock group and the
other two use the next. These clocks toggle together, so their agreement
is invariant. The marker only needs this local comparison.

| Clock relation | Positions in group | Positions cueing the three gates |
|---|---:|---|
| Agree | 3 | 0, 1, 2 |
| Disagree, forward experiment | 4 | 0, 2, 3 |
| Disagree, inverse experiment | 2 | 0, 0, 1 |

In the four-position case one update is silent. In the two-position
case one registration cues two gates. The marker follows the same
advance rule in both experiments, on different tracks. Reversing its
own motion means stepping back along the same track.

## What Lean establishes

[SlipMarker.move](SlipMarker.lean) is a permutation on a bilateral
track. A backward crossing goes to the preceding group's last position.
Theorem once rules out repeated marker states. For every pattern of
agreement and disagreement, cue proves exact equivalence between marker
presence and the previous calculated time. The proof uses cumulative
disagreement counts to index the layout. Each track length uses only
whether the count increased across that boundary. The simulation reads
that relation directly from the live timer bits.

Theorems replaces and delivers carry the equivalence through the phase
recurrence for arbitrary common downstream phases. The untreated endpoint
first differs at the sharp deadline when the source contrast holds.
Earlier work supplies the phase gate and the arrival law.

## What remains supplied

The marker is an extra degree of freedom. Its initial location fixes an
origin. Discrete simultaneous updates, the rotor timing pattern, the
direction of the experiment and blank correction bits are supplied.
The bilateral track avoids assuming an irreversible reset. A finite
chain uses a finite segment for a single pass. Repeated autonomous
launch and reuse are separate questions. The result removes a list of
externally scheduled corrections. It does not derive physical time.

Run atlas/check-slip-marker.sh and python3 -B -m unittest atlas/test_slip_marker.py.
The full timer simulation compares the endpoint traces and all flags
against the scheduled experiment for every layout through seven timing
bits, then checks the two 302-rotor crossing deadlines.
