# What feedback buys for three phase signs

Keep the same three unknown signs and two readings in [−1,1] as in
[the simultaneous model](PHASE_THREE.md). Either report can have arbitrary
absolute error up to r. We now let the noisy first report choose the second
measurement. The sharp thresholds for guaranteed recovery are

| Measurement rule | Required error bound |
| --- | --- |
| Two fixed linear mixtures | r < 1/3 |
| Linear first, adaptive linear second | r < 3/7 |
| Fixed pairwise products allowed | r < 1/2 |

The middle bound holds even if the second measurement can be any bounded
function of the signs and the first report. A linear second measurement
already attains it.

## A switch between sum and difference

For signs a,b,c the first sensor reads (4a+2b+c)/7. Call its noisy report y.

* If |y| < 2/7, read (b+c)/2.
* Otherwise read (b−c)/2.

The eight first readings are equally spaced. Below error 3/7, at most
three consecutive values fit one report. The switch assigns those candidates
distinct second readings from −1, 0, 1. Noise below 3/7 cannot merge them.
The decision uses only the actual report, including any first-stage error.

## Why the first measurement sets the ceiling

For any bounded linear first reading, four inputs fit some common report at
error 3/7. To see this, sort the absolute weights as A ≥ B ≥ C. Their sum
is at most one. Relabelling and reversing signs preserves the input set.

* If B+C ≤ 3/7, fix the first sign and vary the other two.
* Otherwise if B ≥ 2/7, choose opposite signs for A and B and vary C.
* Otherwise use A+B−C, A−B+C and both signs of A−B−C.

In each case four distinct inputs span at most 6/7. Once the same report
has arrived, a second bounded reading can be rounded to one of three
interval centres with error at most 1/3. Two of the four inputs must share
that complete record.

[Lean](PhaseSequence.lean) proves the ceiling and the switch protocol.
Run `sh atlas/check-phase-sequence.sh` and `python3 -B -m unittest atlas.test_phase_sequence`.
