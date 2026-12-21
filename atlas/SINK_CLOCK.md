# A hidden oscillation can leave a one-bit record

Start with either sign of the [hidden pair](HIDDEN_TICKS.md),
(|i⟩ ± |j⟩)/√2, with equal prior probabilities. If the words differ at
every site, every proper subset has the same reduced state for both signs.
An always-on joint detector can learn the sign without being told when
a half-period has elapsed. The detector consumes the original excitation.
Its output answers one question about the initial state. It cannot report
how many cycles have elapsed.

## Autonomous after preparation

Use four states i, j, +sink, −sink. In units with ℏ = 1 set H to
diag(w/2,−w/2,0,0). Use the Lindblad dissipator
D[L]ρ = LρL† − (L†Lρ+ρL†L)/2 with the following fixed operators.

* Dephasing uses √(g/2) diag(1,−1,0,0), with g ≥ 0.
* Capture uses J± = √(k/2) |±sink⟩ (⟨i| ± conjugate(q)⟨j|),
  with k > 0 and |q| = 1. The two sinks have no outgoing transitions.

Adding J±†J± gives k times the projector onto the live pair. Hence the
live block evolves as the undetected block times S(t) = exp(−kt).
Let z be the input sign times q. The two incoming probability currents are

    p±' = (k/2) S(t) [1 ± Re(z exp(−(g+iw)t))].

The total capture rate is phase independent. Only the choice of sink
contains the signal. Integrating with empty sinks gives

    p+ − p− = Re[z G (1 − exp(−(k+g+iw)t))],   G = k/(k+g+iw).
    p+ + p− = 1 − S(t).

For an observer who sees only the eventual sink, guessing the matching
sign succeeds with probability (1 + Re(q G))/2. The detector assumes
a prepared input, a fixed phase reference and ideal absorbing states.
The mechanism of retention is imposed. There is no reset, energy ledger,
or derivation of the irreversible environment in this construction.

## When does dephasing help?

With q = 1 the final bias for the positive input is
k(k+g)/((k+g)²+w²). Raising g from a to b strictly improves accuracy
exactly when (k+a)(k+b) < w². For w > k the optimum is g = w−k.
Damping reduces the contribution of late intervals, including intervals
during which the rotating signal favours the wrong sign.

Choosing a constant detector phase q = (k+g+iw)/|k+g+iw| before the run
gives bias |G|. This is optimal among these phase choices and decreases
strictly with g. A detector that discards arrival time can benefit from
noise in one fixed orientation even while its best attainable phase
sensitivity declines.

| k = 1, w = 3 | Fixed phase | Best constant phase |
|---|---:|---:|
| g = 0 | 55.00% | 65.81% |
| g = 2 | 58.33% | 61.79% |
| g = 5 | 56.67% | 57.45% |

## Verification

[Lean](SinkClock.lean) checks the scalar solution against the current
equations, monotonicity, conservation, probability bounds, limits and
phase comparison. Run atlas/check-sink-clock.sh. The reduction from
the four-state generator is on paper. Run python3 -B -m unittest
atlas.test_sink_clock for independent matrix integration, including
both signs, phase adjustment and the k = 0 control. The numerical checks
compare the full transient to the formula. They do not check the
physical implementation of a joint detector or establish novelty.
