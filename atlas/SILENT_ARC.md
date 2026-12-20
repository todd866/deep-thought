# The same numerical record can hide a point or an interval

Fix a linear readout with nonnegative weights and activations. Call the
set of all nonnegative activations producing a given numerical record
its fibre. Allow the input to select activations freely.

With n channels for n questions, reproducing the full binary cube to
uniform error below 1/2 makes the readout injective. Each attained record
has a one-point fibre. This follows from the [inner box](InnerBox.lean)
argument. A square model can also match every numerical output of the
[twin construction](TWIN_EDGE.md) by taking the identity matrix and
using those outputs as activations. This transfers the work of producing
them to the encoder.

With one more channel the twin model gives an explicit contrast. Write
m = n − 1 > 2. When every requested correction is one, the two special
readings are (m−1)/m and the others are 1 + 1/m. The **entire fibre** of
this record is homeomorphic to the closed unit interval. For 0 ≤ t ≤ 1
its activations are

| Channel | Activation |
|---|---|
| Joint | (1−t)/m |
| Each of the two individual broad channels | t(m−1)/m² |
| Each ordinary channel | 1−t(m−2)/m² |

The original encoder picks t = 0. Increasing t transfers the joint
response to the two individual channels. Each ordinary channel compensates
for the additional signal it receives. Without that compensation the
ordinary readings rise by t(m−2)/m², even though the binary answers
stay unchanged.

Every point on the segment gives identical numerical readings. Measuring
the joint activation J determines t = 1−mJ. More generally the readout
together with J identifies every activation vector for this matrix.
This extra measurement is real-valued, with reconstruction error in t
equal to m times the absolute error in J.

The interval describes possible states. A path along it is compatible
with the observations. The model supplies no equation selecting a path,
speed, physical clock or energy cost.

[Lean proof](SilentArc.lean) · [Exact rational checks](test_silent_arc.py)
at 33 points for each m from 3 to 8. Run `sh atlas/check-silent-arc.sh`
and `sh atlas/check-tests.sh -p test_silent_arc.py`.
