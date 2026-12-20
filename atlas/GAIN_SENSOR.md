# Six gain categories can replace the write counter at readout

The [age label theorem](AGE_LABELS.md) requires six reports to recover
three recent bits as early as write eleven. A separate autonomous counter
needs seventeen internal states to generate them. Here we use the
[oscillators' relative phase](PHASE_MEMORY.md) as the side channel.

At readout after n writes, measure the gain for the next write,
r(n) = (1 − cos(θ₊ − θ₋))/2 = 2ⁿ/(99 + 2ⁿ). The observer receives
both final registers exactly and a label computed from this measurement.
The two registers retain the same noise model as before. We assume at
least eleven writes, with no upper bound or exact count supplied.

## Where to place the thresholds

Use six reference levels r(11), r(12), r(13), r(14), r(15), r(18).
Report the nearest level, breaking ties upwards. In the presence of
bounded absolute gain error ε, this works exactly when

    ε < (r(18) − r(15))/2 = 11354112/8619140681 ≈ 0.00131731.

[GainSensor.lean](GainSensor.lean) proves optimality. Fewer than six
labels cannot suffice even at zero error. At the error boundary even
the full measured gain can coincide for ages 15 and 18, which also
admit identical register pairs with different latest bits.

The first four labels resolve the age exactly. The fifth can cover
ages 15–17 and the sixth ages 16 onward. It is safe for 16 and 17 to
fall into either group. That overlap is why it helps to distinguish
only the ages that create an ambiguity in the requested answer.

## Uniform rounding as a control

With exact gain before quantisation, round to the nearest of equally
spaced levels including zero and one, with ties upwards. The 256-level
codes from age eleven are 243, 249, 252, 253, 254, then 255 permanently.
Every such uniform grid with at most 128 levels merges age 15 with late
ages and fails. Thus a binary uniform sensor needs eight bits. A sensor
using the five tailored thresholds sends a three-bit label.

This compares output widths, not analogue implementation costs. The
tailored comparator needs precise thresholds. The result does not add
sensor error to uniform rounding, prove that measurement is free, or
remove the need for registration triggers. It uses information already
present in the evolving phase difference.

Run `sh atlas/check-gain-sensor.sh` and `sh atlas/check-tests.sh -p test_gain_sensor.py`.
