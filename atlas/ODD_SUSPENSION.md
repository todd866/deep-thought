# Continuous motion between exact wave records

The [completed wave](ODD_ROOTS.md) admits no continuous real-time action
whose unit step is its update. We can nevertheless realise the update
as the return map of a continuous flow on a larger space. This is a
suspension with constant return time one.

At depth i, let P be the period and x the coherent residue at that depth.
Encode it as the phase x/P in turns. Let a shared real parameter t move
this phase to (x+t)/P modulo one. Take all such configurations with the
topology of coordinatewise convergence. Only one fractional phase is
added across the entire hierarchy. At a wrap, the recorded state advances.

[OddSuspension.lean](OddSuspension.lean) checks the following properties.

* The phase encoding preserves every distinction between recorded states.
* Each enlarged state has exactly one representation by a wave record
  and a fractional phase in [0,1). This is a set-theoretic representation.
* The enlarged flow is jointly continuous in time and state. Addition of
  times composes the maps, so running backwards undoes each displacement.
* The period-one coordinate reads t modulo one from a recorded start.
  Returning to the recorded subset occurs exactly at integer times.
  At time one the return map is precisely the earlier wave update.
* The orbit of the zero record approaches every enlarged state. Every
  continuous map from this space to a discrete output is constant.

The last point follows because a continuous discrete reading cannot change
along a real path. The path from zero is dense, so its value fixes the
reading everywhere. A changing exact bit can instead be read only on the
recorded subset, or by a rule with a discontinuity. A real-valued sensor
can vary continuously throughout.

The earlier dyadic half-step stays inside the space of records. After
half a unit of this flow the period-one coordinate is half a turn, so
the system lies outside that space. Both constructions recover the same
update at unit time. The recorded rule alone leaves the interpolation
undetermined.

Real time and the return interval are supplied here. This construction
does not derive a physical clock, irreversible measurement or heat cost.
Run atlas/check-odd-suspension.sh to audit against the wave at df1ba57b8.
