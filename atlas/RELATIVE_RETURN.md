# When two closed paths become each other's phase reference

Start two [four-step loops](PHASE_TRANSPORT.md) at the same representative (1,0). Let their returns be (u,0) and (v,0), where u and v have unit modulus. The Lean theorem `joint` derives the following from the ordered records and the positive-overlap transport rule.

* The separate endpoint records agree for every choice of the paths.
* Combining the first components gives two intensities P = |u+v|² and Q = |u−iv|². Then ((P−2) + i(Q−2))/2 equals conjugate(u)v.

For example v = iu and v = −iu both give P = 2. Their Q values are 4 and 0 respectively. This distinction cannot be extracted by processing the separate endpoint records alone. The joint measurement needs access to the amplitudes.

## Exactly what survives

`sameRead` proves two pairs yield equal intensities exactly when one common phase takes the first pair to the second. This determines the relative phase modulo a turn. Common phase, winding counts and the full trajectories remain unresolved.

`blindSpot` shows why two continuous real readings are minimal. Fix the first arm at 1. Any single continuous real output on the remaining circle agrees somewhere on opposite points, by the intermediate value theorem applied to the difference. The two readings above distinguish those points. The bound concerns continuous real coordinates, not bits, detectors or repeated adaptive measurements.

`washout` gives an exact negative control. Average equally over b and −b in the second arm and both mean intensities become 2 for every relative phase. This concerns the means only. Individual trials can still differ.

The model requires coherent mixing, a calibrated quarter-turn, known unit amplitudes and a stable relative phase across the two readings. It assumes no absolute phase reference. It does not derive these conditions or a mechanism for durable storage.

[Lean source](RelativeReturn.lean) · [Numerical checks](test_relative_return.py)

Run `sh atlas/check-relative-return.sh` and `python3 -B -m unittest atlas.test_relative_return`.
