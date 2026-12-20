# Minimum quadratic action forces simultaneous phase slips

Take the [third-turn transition](HIDDEN_TRAVEL.md) on a unit time interval.
Every mode starts at zero and ends one third of a turn ahead. For every link
j the chord mismatch weighted by 2⁻ʲ must stay at most 2·2⁻ᴺ. Paths are
continuous in each phase. Introduce nonnegative mode weights wⱼ separately
from these measurement weights.

## A precise choice of cost

For any finite set of modes and any time partition, charge each step

    wⱼ · (change in unwrapped angle in radians)² / (elapsed time).

Sum the charges. Repeated timestamps contribute zero. The action is the
supremum over these finite observations, expressed in Lean through all
upper bounds so that a divergent cost cannot be confused with zero.
The model does not charge for link mismatch except through the stated cap.

[PhaseAction.lean](PhaseAction.lean) proves that a finite action path exists
exactly when the weights are summable. In that case the minimum is

    (2π/3)² · ∑ⱼ wⱼ · 16^max(N−j, 0).

The mode-zero contribution alone scales by 16 each time N increases by one.
The whole sum need not scale by exactly 16. Equal positive weights on an
infinite bank give infinite cost. Geometrically decaying weights give a
finite minimum at each fixed N.

## Why the cheapest path synchronises

The phase constraints force a minimum absolute angle advance of
(2π/3)·4^max(N−j, 0) at mode j. A single interval from start to finish gives
the lower bound. Moving each mode at constant angular speed through its
minimum positive advance attains it on every partition. The first N links
remain exact. All later links can reach opposition within the weighted cap.

With strictly positive summable weights, **every minimiser puts every link
j ≥ N at opposition at the midpoint**. Splitting the interval in half
adds the square of twice the midpoint angle minus the endpoint angle to
the endpoint cost, mode by mode. No excess at any positive-weight mode
can be offset elsewhere. Every tail mode must therefore be at one sixth
of a turn at the midpoint. Four times that phase differs by half a turn.
The earlier [one-link-at-a-time route](PHASE_SLIPS.md) minimises the
fastest mode's travel but cannot minimise this whole-bank action.

## Limits and verification

The theorem uses normalised time. Rescaling every interval to a total
duration T > 0 divides every charge by T. Physical interpretation requires
a separate law. Choosing weights as half-inertias gives a kinetic action
interpretation for smooth rotations. A quadratic drag law would instead
assign a dissipation cost. No heat, free-energy principle, or spontaneous
selection of the path follows from the topology alone. Interactions or
penalties for simultaneous mismatches could change the optimum.

Lean checks `leastTurn`, `feasible`, `optimum`, `finiteIff`, `rigidMid`,
`simultaneous` and `serialExcluded`. Run `sh atlas/check-phase-action.sh`
and `sh atlas/check-tests.sh -p test_phase_action.py`. The finite controls
use exact turns and check time rescaling, excess cost and tail weights.
