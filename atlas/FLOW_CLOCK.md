# A clock hidden during a slow clear

[Batch clock](BATCH_CLOCK.md) charged d² for removing d facts in one step.
Allow the device to spread that removal across t equal slots. What survives?

## Physical assumptions

Each cleared fact sends charge Q through one shared, fixed resistor R.
Assume constant current within a slot of duration τ. By
[resistive power](https://phys.libretexts.org/Bookshelves/University_Physics/University_Physics_%28OpenStax%29/University_Physics_II_-_Thermodynamics_Electricity_and_Magnetism_%28OpenStax%29/09%253A_Current_and_Resistance/9.06%253A_Electrical_Energy_and_Power),
sending v units of charge Q in a slot dissipates R Q² v² / τ. In units
of R Q² / τ the exact heat for a removal of d units is

    Σ vᵢ² = d²/t + Σ (vᵢ − d/t)².

Uniform discharge uniquely attains the minimum. The square law for one
slot follows from this implementation. Independent parallel resistors or
charge recovery change the model. No universal logical erasure cost follows.

## Optimal operation

Each slot either writes one unit with net value k² + 2k or drains v units
at cost v². Write value includes any write costs and is assumed. For any
schedule of m slots returning to its initial charge, Lean proves

    m k² − total payoff = Σ over drain slots (vᵢ − k)².

Consequently every schedule attaining the bound drains exactly k per
drain slot. The statement even allows signed currents. Physical examples
use nonnegative discharge and feasible stocks. For positive integer k,
k writes followed by one drain attain the bound if capacity permits.

At optimum, each slot advances physical stock by one modulo k+1. At
settled boundaries where stock agrees with the integer record, its size
therefore reports elapsed slots modulo k+1 relative to the starting size.
A closed optimal schedule must last a multiple of k+1 slots.

## The same device with two display policies

For k = 2, write four facts and discharge twice at rate two. Both versions
earn 24 over six slots. The last two slots can be treated as a single batch.

    elapsed                 0 1 2 3 4 5 6
    physical stock          0 1 2 3 4 2 0
    display held until end  0 1 2 3 4 4 0
    clock phase             0 1 2 0 1 2 0

A snapshot of the held display at 4 cannot distinguish phases 1 and 2.
For t consecutive possible ages of the same display starting at a known
phase, the exact number of auxiliary labels needed is min(t,k+1).
The lower bound counts distinct phases. The upper bound stores age modulo
that number. This is a readout bound, with no claim about controller cost.
If the starting phase is unknown, the upper bound need not apply.

Equal slots, a shared channel and a write incentive are inputs. The result
relates heat, clock phase and registration delay under these assumptions.
It leaves open how the system selects an operating point or a time scale.

[Lean](FlowClock.lean) uses real flows and cumulative change from initial
stock. Run `atlas/check-flow-clock.sh` and `python3 atlas/test_flow_clock.py`.
