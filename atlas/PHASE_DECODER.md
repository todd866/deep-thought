# A binary objective forces a running circle representation

Consider the [one-pass cosine experiment](STREAM_READER.md). Keep the
[persistent class](PERSISTENT_FLAG.md) assumptions, including deterministic
finite registers, a blank start, independent uniform angles under the prior
mixture, fixed contrast δ in (0,2/π), and register path entropy per step
at most αR + O(1) nats. Here m = n−1, A = 2/π, α = δ/A and
R = (ln(am)+ln ln(am)+1)/2 with a = π²/6. Each update has only the
previous state and current angle as inputs. The final sign g takes values
±1 and signed contrast is E[g cos Uₙ]. The active event C depends only
on the first m state transitions, before the final angle arrives.

**Result.** Write Uᵢ for the sum of angles through step i. There are
explicit functions zᵢ from the step-i register to the closed unit disk
and a deterministic j = o(m) such that, conditional on the active class C,

    max_{j ≤ i ≤ m} |zᵢ(Sᵢ) − exp(i Uᵢ)| → 0 in probability,
    Σ_{i=j+1}^m |zᵢ(Sᵢ) − exp(i θᵢ) zᵢ₋₁(Sᵢ₋₁)|² → 0 in probability.

Thus even the *sum* of squared rotation errors vanishes. The decoder
needs the current register and step index only. It can be computed from
the transition rules and the final decision function. No circular state
labels, additive updates or reversible implementation are assumed.

## Construct the decoder backwards

Use i in subscripts for the index and on the exponential's argument for
the imaginary unit. For the final sign g(s,t), with t the last angle,
define using normalised circle measure

    zₘ(s) = E_t[g(s,t) exp(−i t)] / A,
    zᵢ₋₁(s) = E_t[exp(−i t) zᵢ(updateᵢ(s,t))].

The last coefficient has modulus at most one by rotating to the real
axis and integrating |cos|. Every earlier coefficient is also in the
unit disk. With Vᵢ = exp(−i Uᵢ) zᵢ(Sᵢ), independence of the next angle
gives E[Vᵢ | history through i−1] = Vᵢ₋₁. This is a complex martingale.
Yᵢ = Re Vᵢ has terminal expectation equal to achieved contrast divided by A.

## Why one terminal constraint controls all earlier steps

The [class proof](PERSISTENT_FLAG.md) gives Pr(C) → α and
|E[1_{Cᶜ} Yₘ]| ≤ 1/m. The latter follows by conditioning on each register
path, since C is a path event and the product harmonic bound applies to
each path separately. Hence E[1_C (1−Yₘ)] → 0. That proof also supplies
an indicator T known at step j = o(m) with Pr(T ≠ 1_C) → 0. Replace
1_C by T to obtain ε = E[T(1−Yₘ)] → 0. This replacement is essential
because conditioning directly on future path membership can invalidate
the martingale identity.

On T = 1 take the first time from j through m with |Vᵢ−1| ≥ r. Each
first-hit event is known by its step. There 1−Yᵢ ≥ r²/2 by the disk
bound. The expected defect restricted to this event equals its terminal
value in expectation. Summing disjoint hits bounds their total probability
by 2ε/r². Returning to C costs at most Pr(T ≠ 1_C) before normalisation.

For the second result use conditional orthogonality of martingale increments.

    E[T Σ |Vᵢ−Vᵢ₋₁|²]
      = E[T |Vₘ−1|²] − E[T |Vⱼ−1|²] ≤ 2ε.

Markov's inequality and the same change of event give convergence in
probability on C. There is no assertion of conditional mean convergence
for the unbounded sum after that change of event.

## What the geometry means

Given T = 1, the sequence of running phases from j+1 through m has
product uniform law modulo 2π. Each new independent angle makes its sum
uniform even given the past. Conditioning on C instead changes that joint
law by o(1) in total variation because the events differ with vanishing
probability and α > 0. Thus on active paths the decoder must cover the
circle. A constant near one cannot meet the tracking requirement.
The decoded finite states themselves remain discrete. Their proximity
to these phases is a coupling statement, not total variation convergence
to a continuous law or a claim that the state graph is a topological circle.

The same terminal defect implies the binary answer agrees with the ideal
cosine sign with probability tending to one on C. The last angle is fresh
even given C, so the expected |cos| there is A. Each disagreement loses
twice |cos|. Discard an arbitrarily small neighbourhood of the cosine
zeros and then let its width tend to zero.

Reversibility alone does not suffice. With W equally spaced bins and
m = W², the reversible accumulator retains first harmonic
sinc(π/W)^m → exp(−π²/6), strictly below one. The near-minimal path budget
at fixed positive contrast is what forces accurate tracking on active paths.

[Decoder](phase_decoder.py) integrates equal-bin updates with supplied
terminal coefficients. [Tests](test_phase_decoder.py) scramble state labels
independently at each step, check the variance identity on arbitrary
transitions and compare two bin scalings. [Lean](PhaseParity.lean)
checks the disk inequality, finite variance identity and first-hit sum.
The martingale and limit arguments remain analytic.

[Response topology](BEHAVIOR_LOOP.md) identifies a persistent loop in the selected states from common future probes.
