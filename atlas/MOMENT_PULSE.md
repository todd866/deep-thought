# A reversible phase drive for collective readout

[Lean proof](MomentPulse.lean) replacing the discontinuous exchanges in
[the two-register construction](MOMENT_DUPLEX.md).

Give each site a fixed amplitude aⱼ and an unwrapped phase θⱼ. The
sensor reads ∑ 25⁻ʲ sin θⱼ. Initially all phases are zero. To read a
known address k with aₖ = ±1, use a sequence of externally selected
pulses, each lasting π/2 in units of the maximum angular speed.

* The first pulse drives k and its immediate neighbours at rate aₖ.
* Each subsequent pulse drives only the next outward sites. Each has
  angular velocity equal to the sine of its inward neighbour's phase.
* Every site outside the active set has zero angular velocity.

The rate at an active site depends only on a fixed input or on a phase
that stays still during that pulse. Thus the exact flow for duration u is
θⱼ ↦ θⱼ + u rateⱼ. Lean checks the differential equation, locality,
unit speed bound for bounded inputs, composition in u and inverse flow.
The dependence on phase within a pulse is smooth. Switching the active
sites gives a piecewise driven system.

After t ≥ 1 pulses each reached phase is exactly aₖ π/2. Its sine drives
the next site at the full signed rate. The sensor therefore returns

    aₖ ∑ 25⁻ʲ    for max(0,k−t) ≤ j ≤ k+t.

This matches the [local broadcast threshold](MOMENT_CONE.md). A smaller
absolute read error preserves the sign. The earlier optimality theorem
uses bounded state registers. Here the unwrapped phases are real and the
sensor contributions are bounded. We verify the achieved response.

Reversing the order and negating each drive restores even nonblank initial
states exactly, assuming nondisturbing observation. Successful reading
requires the specified preparation. The controller knows the address,
schedules and freezes sites, and supplies the drive. This does not derive
autonomous entrainment, a thermodynamic cost, or a clock from the dynamics.

Run `sh atlas/check-moment-pulse.sh` from the repository root.
