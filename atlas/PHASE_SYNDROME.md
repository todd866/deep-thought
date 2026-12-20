# A permanent bit held only in a correlation

Take N ≥ 2 copies of the [hidden shift](PHASE_PROBE.md). Each driver
follows its own reversible law. At each three-step sample, require that
the number of true hidden bits has the same parity b at every sample,
past and future. This selects two invariant sets of initial conditions.

For three drivers, any two binary histories can be chosen freely. The
third history is their bitwise XOR for even parity and its complement
for odd parity. The same principle holds for any number of drivers.

## Exactly one bit

* Omit any one driver. Every possible assignment of complete histories
  to the others admits both values of b. No observations of that subset
  alone can determine b without further assumptions.
* With all drivers, threshold each current second coordinate at 0.35
  and take parity. This reads b at every sample even with additive
  errors strictly below 0.04 in each coordinate. This requires internal
  access. All the original visible point trajectories remain identical.
* Every continuous metric-valued quantity preserved by the three-step
  update on these two sets is constant within each set. It can therefore
  take at most two values. The parity readout attains both.

The last claim follows by joining two histories of equal parity across
a common cut. The joined history retains the same parity and visits
arbitrarily small neighbourhoods of the two states. A continuous
invariant must have the same value at both.

## Reading a memory and keeping it stable

The construction assumes the correlation in the initial conditions.
It does not explain how interacting systems would create or repair it.

If the restriction is removed, changing a single driver's starting
state by at most 1/(8 · 63^k) can prescribe the entire parity sequence
from sample k onward while preserving all earlier hidden bits. This is
a change to the initial condition. The 0.04 tolerance concerns readout
errors that leave the dynamics alone.

[Lean source](PhaseSyndrome.lean) · Run `sh atlas/check-phase-syndrome.sh`
and `python3 -B -m unittest atlas.test_phase_syndrome`.
