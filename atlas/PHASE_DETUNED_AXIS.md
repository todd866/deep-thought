# Unequal frequencies with the program stored in the phases

Eight carriers obey the same [periodic coupling rule](PHASE_AXIS.md),
now with individual natural angular frequencies νᵢ and gain g > 0.

    θᵢ′ = νᵢ − (g/2) sin(2(θᵢ − θ₀))

The reference is carrier 0. Its own feedback vanishes. Reversing
any carrier by a half-turn leaves the feedback unchanged.

## A sufficient operating range

Suppose |νᵢ − ν₀| ≤ 4g/17 for every carrier. Choose the reference axis
as the initial zero, allowing its own half-turn sign. Each follower
can start within π/4 of either orientation of that axis. The proof
constructs trajectories for every such choice. For every sample time

    t ≥ 5 log(16)/(4g)

the [triggered controller](PHASE_MOVING.md) selects the intended operation
for every address and sign pattern with additive error at most 1/1024.
The 128 relative classes use the same coupling. The deadline concerns
sampled control accuracy. Exact phase settling can take indefinitely long.

## Derivation

Choose |rᵢ| ≤ 1/4 solving νᵢ − ν₀ = g rᵢ/(1+rᵢ²). In a frame rotating
with the reference, use either orientation plus arctan(u), where

    λ = g(1−r²)/(1+r²)
    y = x exp(−λt)
    u = (r+y)/(1+ry).

The initial tangent u₀ selects x = (u₀−r)/(1−ru₀). The theorem
`initialRange` proves |x| ≤ 1 for |u₀| ≤ 1. The denominator stays
positive. The derivative gives the stated periodic law, and λ ≥ 4g/5.
After the deadline |y| ≤ 1/16 and |u| ≤ 1/3. After removing the
encoded half-turns, neighbour mismatch has cosine at least 3/4.

The guaranteed band is conservative. A constant relative phase is
impossible for |νᵢ − ν₀| > g/2 by the maximum available torque. The
gap between these two bounds leaves room to improve the control result.
This is an analytic model with reference coupling and specified initial
basins. It does not establish biological implementation or spontaneous
selection of the initial signs.

Run `atlas/check-phase-detuned-axis.sh` for [PhaseDetunedAxis.lean](PhaseDetunedAxis.lean).
