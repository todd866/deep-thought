# One feedback bit makes three channels usable in two readings

Take the [three independent signs](PHASE_THREE.md) a,b,c. Keep exactly
the same menu of three sensors throughout.

| Channel | Reading |
| --- | --- |
| Correlation | (3a + b − ac + bc)/4 |
| Difference | (b − c)/2 |
| Sum | (b + c)/2 |

Every fixed pair confuses some inputs even with perfect precision.
Starting with either linear channel also fails with an adaptive second
choice from this menu. Its zero reading leaves four candidates, and each
remaining channel has just three possible outputs.

## The order that works

Read the correlation channel first. If its noisy report is negative, read
the difference. Otherwise read the sum. Keep both reports. Just one bit
controls the switch.

| True first value | Remaining inputs | Second channel required |
| --- | ---: | --- |
| −1 | 3 | Difference |
| 0 | 2 | Either |
| +1 | 3 | Sum |

The first and second errors can each have any magnitude up to r, with
r < 1/2. The sign near zero can be unreliable without spoiling recovery.
The decoder knows which channel was selected from the first report.
At r = 1/2 any bounded two-query strategy can be forced to return one of
only four report pairs by rounding each answer to ±1/2. That cannot
identify eight inputs.

## A separate error in the switch

If the comparator sees an additional offset bounded by s, the same
guarantee holds exactly when r < 1/2 and r+s < 1. Here the decoder has
the original first report and knows the selected branch, or knows the
comparator rule including its offset. The theorem quantifies over fixed
offset functions of the first report. It does not assume an unknown
branch can always be inferred from that report. For instance (−1,+1,+1)
with the difference channel and (+1,−1,+1) with the sum channel both
return (0,0). An arbitrarily small unknown switch offset can hide the
distinction if the channel identity is lost.

The [3/7 ceiling](PHASE_SEQUENCE.md) for a linear first reading applies
to the broader class allowing arbitrary bounded second channels.
The noiseless impossibility above is specific to the three listed channels.

[Lean](PhaseOrder.lean) proves the switching criterion, comparator bound,
order obstruction and global ceiling. [Exact tests](test_phase_order.py)
enumerate all 81 noiseless decision trees. Only two work, differing in
their choice at zero. Run `sh atlas/check-phase-order.sh` and
`python3 -B -m unittest atlas.test_phase_order`.
