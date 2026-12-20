# Fixed energy and a bit that escapes every fixed finite linear reader

Use square-summable real amplitudes indexed by all integers. At each step,
shift the amplitudes one place to the right. The inverse shifts left.
Lean verifies that distances are preserved for the entire space. Squared
norm is the model's energy. A pulse of amplitude +1 or −1 has energy one
at every position.

## Two separate questions

**Has the pulse left its starting point?** Begin at position zero with a
positive pulse. Its distance from the starting state is √2 at every later
step. The [permanent record criterion](MOMENT_RECORD.md) gives a sign change
with margin √2/2, with rewind amplification exactly one. Even the local
reading 1/2 − x₀ changes sign permanently with margin 1/2. The orbit is
bounded but contains infinitely many points separated by √2, so it cannot
fit inside a compact subset.

**Which sign is travelling?** This asks for the original sign at any
unknown position from a fresh snapshot. The sign itself never changes.
For a fixed linear sensor with square-summable weights w, the reading is
±wᵢ at position i. A response of magnitude at least r > 0 on N distinct
sites requires N r² ≤ ‖w‖². For a unit sensor at threshold 0.1, this
permits at most 100 sites.

For any fixed finite bank and any positive per-channel noise allowance,
arbitrarily late sites admit exactly the same noisy response for both
signs. Every channel can report zero. No processing of that snapshot can
guarantee recovery. A tracking sensor or a reader that remembers the
initial sign falls outside this statement.

## A global reading

Let S be all negative unit pulses. Use the distance to S minus √2/2.
This single nonlinear output changes by at most the norm of a perturbation.
It reads −√2/2 on every negative pulse and +√2/2 on every positive pulse.
No equally sensitive scalar reader can have a larger uniform margin,
because opposite signs in different locations are only √2 apart.

The reader assumes global access to infinitely many amplitudes. One scalar
output does not imply one cheap physical measurement. The example isolates
the role of noncompactness and sensor access. It does not identify a
physical substrate or derive a thermodynamic law.

[MomentShift.lean](MomentShift.lean) contains the proofs. Run
`sh atlas/check-moment-shift.sh` to check Lean and the axiom audit.
