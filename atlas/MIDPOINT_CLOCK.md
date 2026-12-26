# Two internal marks recover a hidden amplitude

The [return-only clock](TRIT_INDUCTION.md) can miss a coordinate forever. Keep the very same five cells and take readings at 00000 and 11111. Starting at zero, the second pattern occurs exactly at tick 121 modulo 243. The observer can detect it by testing the current state. No separate elapsed-tick counter is needed.

For a hidden half-turn of 3, 9, 27, 81 or 243 ticks, this one pair maximises the absolute determinant of the two observations among **all integer spacings**. A reading only at each return to zero gives determinant zero in every one of these cases.

The [stream proof](RELAY_STREAM.md) extends this trigger to every finite depth and shows why waiting for the infinite chain would fail.

## Why it works

The [record](DRIFTING_RECORD.md) retains x, y and a projection of the fixed pair (z,w). With d ticks per half-turn and t ticks between samples the two projection rows have determinant of magnitude

    G(d,t) = |sin(πt/d)|.

This is the area spanned by the two unit rows. At zero area the projections lie on one line. At maximal area they resolve the two unknowns as independently as integer sampling permits.

Let m > 2 be the clock period. A single spacing maximises G for every divisor d > 1 of m **if and only if m is odd**.

* For odd m, the quotient m/d is odd. Hence (m−1)/2 reduces to (d−1)/2 modulo d, as close as possible to the ideal quarter-turn. Every such determinant is at least √3/2, attained for d = 3.
* For even m = 2r, an optimal reading for d = m has sine of magnitude one. Doubling the angle gives zero sine for d = r. A one-tick spacing does better for r > 1.

The pattern that triggers the second registration does not need to know which divisor governs the hidden motion. Reconstructing the amplitudes still requires calibrated phases, a retained first observation, and fixed amplitudes in the rotating frame. This gives a schedule for any one of the listed motions. Two readings cannot generally separate an unknown mixture of them. The model supplies synchronous updates and does not price the comparison or storage.

## Checks

Run `atlas/check-midpoint-clock.sh` and `python3 -B atlas/test_midpoint_clock.py`. [Lean](MidpointClock.lean) covers arbitrary periods for the spacing theorem and the specific five-cell relay for the internal trigger. The [tests](test_midpoint_clock.py) enumerate every spacing for periods 3 through 256 and check numerical recovery. No claim of historical priority is made.
