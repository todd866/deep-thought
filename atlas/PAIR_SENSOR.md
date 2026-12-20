# How many bits detect a pair of changes?

On the [selector](Selector.lean) diagnostic cube every site is either east or
probe. Reset emits its ordinary tag. A switch at a site exchanges the two
tags there. Before the response an observer retains b bits about the input.
Afterwards it sees all output tags. It must stay silent at reset and flag
every one-site or two-site switch, on every input.

[Lean](PairSensor.lean) proves this is possible exactly when 2^b ≥ n + 1.
At ten sites the minimum is four bits.

Pick a cube vertex and its n immediate neighbours. Any two of these n + 1
inputs differ at one or two sites. Switching those sites on the first input
produces exactly the reset response of the second. If their records coincide,
even an arbitrary alarm must fail on one case. This argument applies around
every vertex. In `Works`, choosing the same endpoint twice tests reset,
choosing the centre and a neighbour tests one switch, and choosing distinct
neighbours tests two. Every pair of sites occurs by moving the centre one
step from the desired input along the first site.

For a matching construction give each site a different nonzero b-bit label.
Record the XOR of the labels at probe sites. Compare it with the XOR read
from tag 4 sites after the response. A switch toggles its label. Two distinct
labels cannot cancel. Lean constructs these labels by translating an arbitrary
embedding of the centre and neighbours so the centre has label zero.

Three labels can cancel (1 XOR 2 XOR 3 = 0). This is the familiar binary
Hamming code construction. The application here is an exact measurement
budget for the selector. It neither identifies which pair changed nor
guarantees detection outside the diagnostic cube. The [one-bit statistical
result](RESIDUAL.md) allows missed trials and has a different objective.

Run `sh atlas/check-pair-sensor.sh` and
`sh atlas/check-tests.sh -p 'test_slip_pair_sensor.py'`.
