# Commanding the 145-state six-phase cyclic register

This extends the 145-state six-phase memory in
[PACKED_PHASE.md](PACKED_PHASE.md) on the circumference-50 torus, keeping
the same feedback map, two-sided distortion 18, and per-step disturbance
radius 8.

The centres `orbit k` = 50kv/145 (mod 50) form a cyclic subgroup
with v = (1, 61, 34, 22, 17, 2). Thus
`orbit i + orbit k = orbit(i+k mod 145)`. Applying one common
six-component translation `orbit k` after feedback and before noise
shifts label `i` to `i+k mod 145` for arbitrary sequences.

Torus translation is an isometry under maximum wrapped distance, so the
composed step and its inverse preserve distortion 18. Feedback contracts
the protected cube of radius 144/17 to 8/17 around `orbit i`,
translation moves it to `orbit(i+k mod 145)`, and disturbance up to 8
stays inside that target cube.

The same symmetry limits control. If one label returns to itself, the
sum of the commands is zero modulo 145, so every label returns to itself.
No fixed sequence can swap two labels while preserving a third. This
restriction applies to these translations. State-dependent control
would require a separate analysis.

[Lean proof](PhaseCommand.lean) · [Verification script](check-phase-command.sh)
