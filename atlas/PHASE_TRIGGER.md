# The visible signal can tell us when to look

The [ring readout](PHASE_RING_READ.md) needs all eight hidden amplitudes
to be appreciable at once. In the same model, two scheduled observations
of the visible magnitude suffice to detect such an opportunity.

For each requested phase, use the following rule on a unit-duration run.

1. At 9/32, trigger the ring if the measured magnitude is at most 339/512.
2. Otherwise repeat the test at 23/32. If it fails, try the next request.

Only the current reading is needed. For visible magnitude error at most
1/512, every accepted observation guarantees that each hidden magnitude
is at least 1/16. The same trigger works for every hidden sign variant.
The simultaneous ring therefore distinguishes all 128 relative sign
classes with one known missing comparison and absolute error strictly
below 1/256 per remaining intensity difference.

## Why these times work

Winding forces a visible zero for some request. Speed 3 and the two unit
endpoints put the zero between 1/3 and 2/3. One of the two observation
times lies within 7/32 of that zero. The true magnitude there is at most
21/32, enough to pass despite sensor error.

Conversely an accepted reading bounds the true magnitude by 85/128.
Each hidden coordinate started or ends at zero and has speed at most 1,
so its magnitude is at most 9/32 at either observation. Conservation
leaves each coordinate at least 1 − (85/128)² − 7(9/32)² = 87/16384
in squared amplitude, more than (1/16)².

## What finite search means

By continuity an open set of requests has enough margin to pass.
Any dense sequence reaches that set after finitely many trials. The
index can depend on the response family. The theorem gives no uniform
trial count. For a finite grid, a sufficient condition is coverage of
both visible magnitudes to within 1/256 as formalised in `find`.

This assumes repeatable trials of a fixed family, a clock, access to
the visible magnitude without disturbing the trajectory, and the ability
to couple the ring at the trigger. The visible readings alone still
reveal no signs. The additional interaction supplies that information.

Run `atlas/check-phase-trigger.sh` for [PhaseTrigger.lean](PhaseTrigger.lean).
