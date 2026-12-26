# Learning the rhythm without knowing the phase step

[Drifting Record](DRIFTING_RECORD.md) assumed calibrated phases. Keep the two fixed channels and observe only the changing third channel here. Suppose each successive registration advances the same unknown angle a. No phase labels, external reset or known launch orientation are needed. We still assume an ordered sequence and a constant step. This leaves the origin of regular sampling open.

## Four readings suffice and sometimes three fail

Write xₙ = z cos(na) + w sin(na). With c = cos a, the sequence obeys xₙ₊₂ + xₙ = 2c xₙ₊₁. Fit the two available equations jointly.

    c = [x₁(x₀ + x₂) + x₂(x₁ + x₃)] / [2(x₁² + x₂²)]

If both middle readings vanish, the whole sequence vanishes. Set the fitted coefficient to zero in that case. Otherwise the formula is exact. The sequence 1, 0, −1 can continue with 0 or −1 for steps π/2 or π/3 respectively, taking z = 1 and w = −cot a. So three consecutive scalar samples cannot always predict the fourth.

After learning, store (c,u,v). The update (c,v,2cv−u) can run backwards by (c,u,v) ↦ (c,2cu−v,u). This is a reversible computation over exact real registers. The proof does not make fitting or discarding the original samples reversible. Simultaneous reflection (a,w) ↦ (−a,−w) preserves **every** sample. Perfect replay leaves the physical direction ambiguous.

## Stable prediction despite unstable parameter recovery

Two admissible signals with first four readings within ε of each other differ by at most 15ε on the fifth. Their difference r obeys the product of the two recurrence operators, giving

    r₄ = 2(c+d)(r₃+r₁) − (2+4cd)r₂ − r₀.

The constant follows from |c|, |d| ≤ 1. For two candidate signals each fitting a noisy record to ε, use 30ε. This bounds disagreement between valid candidates, without a guarantee for unconstrained fitting to noisy data or long forecasts.

### Why 15 is optimal without an amplitude cap

On paper, set c = 1−1/n, d = 1−2/n for integers n ≥ 4, v = (1+d)/(c−d) and u = (2c+1)v. Start the respective recurrences at (u,v) and (u−1,v+1). Each is a real sinusoid since its coefficient lies strictly inside (−1,1) and we can choose w = (x₁−cx₀)/sin a. Substitution gives r₀…r₃ = (1,−1,1,−1), then r₄ = −15 + 24/n − 8/n². Thus the ratio approaches 15. The individual amplitudes can grow without bound. The exact rational tests check three members of this family. The limiting argument is separate from the formal upper bound.

The [Lean file](UnknownStep.lean) checks the recurrence, exact fit, replay, ambiguity, lower bound and one-step error estimate. Run `atlas/check-unknown-step.sh` and `python3 -B atlas/test_unknown_step.py`. These are elementary oscillator identities. The contribution to the programme is the separation between prediction, knowledge of hidden orientation and the timing assumption that survives both.
