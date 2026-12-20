# When a pair of rotating phases makes a history readable

The [previous example](GAIN_MEMORY.md) prescribed a changing input gain.
Here a pair of coupled phases produces the gain through a cosine readout.
In this model the last three bits become reliably recoverable on write
eleven. The common rotation frequency can take any real value.

## Continuous interaction

[PhaseODE.lean](PhaseODE.lean) verifies the following explicit solution
by differentiation. For each of the two phases, the other is indexed j.

    θᵢ′ = ω + (ln 2)/4 · sin(θᵢ − θⱼ)
    θ±(t) = ωt ± arctan(exp(t ln 2 / 2) / √99)

The interaction is repulsive. A small initial phase difference grows
towards half a turn. Exact coincidence would persist under the same law.
The carrier frequency ω cancels in the difference. The first input gain
is 1 and the second is the projection of one unit phase vector onto the
other, cos(θ₊ − θ₋). At integer samples n starting at zero, the half
difference of the gains is exactly

    r(n) = 2ⁿ / (99 + 2ⁿ).

## What can be inferred from the final pair

Each write uses the next sample. Both coordinates start at zero.

    x′ = (x + 2b)/3 + g + a
    y′ = (y + 2b cos(θ₊ − θ₋))/3 + g + c

The bit b is unrestricted. Shared drift g is arbitrary at every write.
Local errors a and c each have magnitude at most 0.01. Length is known
and the two final coordinates are read exactly.

[PhaseMemory.lean](PhaseMemory.lean) constructs indistinguishable pairs
of histories at every length from three to ten. At ten, compare seven
ones followed by 000 with seven zeros followed by 100. Small constant
opposing errors in the half-difference suffice to close the gap.
The shared offset can hide the complementary sum.

For every length from eleven onward, equal final coordinates force
agreement on all three most recent bits. The proof uses the [common
gain estimate](GainTrace.lean) to bound the interference of all earlier
inputs. It does not require a reset or observing the path.

The first sample with negative second gain is n = 7, at write eight.
That sign change alone does not make the three-bit history reliable.
The system also never needs to reach exact opposition.

## Scope

The phase trajectory is independent of the data. The two registers
store the history. The phase interaction changes how the data enter
those registers. This construction assumes repulsion, an initial offset,
a projection rule and an external sampling clock. It does not establish
that oscillators select such a coupling spontaneously, that the registers
are thermodynamically reversible, or that a particular physical system
implements them. Eleven depends on the model and its parameters.

Run the atlas scripts check-phase-ode.sh, check-gain-trace.sh,
check-gain-memory.sh and check-phase-memory.sh. The exact enumeration
in test_phase_ode.py covers lengths through twelve, alongside numerical
derivative and sampling checks. The Lean proof covers all later lengths.
