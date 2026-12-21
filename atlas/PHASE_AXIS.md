# A coupling that aligns carriers and preserves a program

Use one of eight carriers as the reference. Each carrier follows the
same periodic rule, including the reference itself.

    θᵢ′ = ω − (g/2) sin(2(θᵢ − θ₀)),    g > 0.

A half-turn of either participant leaves the coupling unchanged. The
carrier therefore has two stable orientations along the same rotating
axis. The feedback has no turn counter or separate input for the bit.

## How it retains a distinction

Choose initial offsets arctan(xᵢ) plus either zero or π, with x₀ = 0.
The exact trajectory replaces xᵢ by xᵢ exp(−gt) and adds ωt. The sign
of the cosine relative to ωt never changes. The Boolean in this formula
labels the initial half-circle. The theorem `internal` verifies the
differential equation using only the phases and two scalar parameters.

The two opposite orientations encode a sign. Across eight carriers
the 256 masks reduce to 128 relative classes because the [readout](PHASE_RING_READ.md)
ignores a simultaneous half-turn. All masks use the same coupling law.

## When the program works

After T = log(1 + 3∑ᵢ |xᵢ|)/g every residual tangent has magnitude
at most 1/3. The cosine of the difference of two residual angles is
at least 3/4. With the [triggered amplitudes](PHASE_TRIGGER.md), the
[controller](PHASE_MOVING.md) then gives the intended operation on
any fresh input at any sample time t ≥ T with control error ≤ 1/1024.
The readout acts directly on rotated baseline amplitudes.

The construction assumes equal natural frequencies and a reference
carrier coupled to each follower. The [unequal-frequency model](PHASE_ENTRAIN.md)
uses a different law. Exact quadrature relative to the reference is
outside these open basins. The initial orientations supply the choices.
This proves retention and capture for the exhibited trajectories,
without deriving program selection or a biological implementation.

Run `atlas/check-phase-axis.sh` for [PhaseAxis.lean](PhaseAxis.lean).
