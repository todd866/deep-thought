# When a clock lives entirely in a correlation

Two sites can each look stationary while their joint reading alternates
forever. In this model the deciding question is whether the dynamics
can distinguish something that all the noise channels leave unresolved.

## Finite diagonal model

Use a fixed energy H(i) and real diagonal noise channels Lₑ(i) on the
same finite basis. Include square roots of noise strengths in L. Set

    gᵢⱼ = Σₑ (Lₑ(i) − Lₑ(j))²,    ωᵢⱼ = H(i) − H(j).
    ρᵢⱼ(t) = ρᵢⱼ(0) exp(−gᵢⱼ t − i ωᵢⱼ t).

[Lean](HiddenTicks.lean) verifies the initial value and entrywise
differential equation. In matrix notation the generator is
−i[H,ρ] − Σₑ [Lₑ,[Lₑ,ρ]]. The identification follows by multiplying
out diagonal matrices on paper. The physical time domain is t ≥ 0.

Group basis words by their complete tuple of noise readings.

* If H is constant within each group, every fixed observable converges
  for every initial matrix. The limit retains exactly the within-group
  entries. This permits a permanent memory even when all readings settle.
* Otherwise choose two words in one group with unequal energy, ordered
  so ω > 0. Start in their equal positive superposition. Twice the real
  part of their coherence alternates between +1 and −1 at nπ/ω. The
  environment gives the two words identical phase shifts, while the
  energy difference advances their relative phase.

These are the all_readings, existence, perpetual and signal results.
They concern the explicit evolution above. Varying Hamiltonians,
noncommuting noise, measurement back-action and driving a dissipative
steady state require separate arguments.

## Hidden from every proper subset

The local_expectation theorem allows any observable whose matrix elements
vanish between different values of an omitted label. If that label
distinguishes the two words, the observable has exactly its initial
expectation for all t. For complementary bit strings, any omitted bit
does this. Thus the joint signal can require all sites. In particular
the product of all X operators swaps the two words. On this state its
expectation is precisely the joint reading.

Take 01 and 10 with energies +½ and −½. Both single-site reduced states
stay I/2. Choose one channel L = √κ diag(0,b,a,a+b). Then

    ⟨X ⊗ X⟩ = exp(−κ(a−b)² t) cos t.

At the nth half-period the absolute contrast is at least δ in (0,1]
exactly when κ(a−b)² nπ ≤ −log δ. Halving a nonzero mismatch multiplies
the envelope lifetime by four. The integer sample count involves rounding.
Lean checks the normalized rate and sample threshold. The independent
matrix test checks both marginals, the complex coherence, X ⊗ X and the
scaling with explicit κ. The [single-qubit limit](PEAK_CLOCK.md) assumes
positive dephasing on the relevant coherence. Here the effective gap
vanishes at exact matching, even if κ is large.

## A clock can also lose its signal by suppressing noise

Suppose a fixed coefficient vector c satisfies ω = Σₑ cₑ(Lₑ(i)−Lₑ(j)).
Then ω² ≤ ‖c‖²g. For a sample of contrast ≥ δ at T = nπ/ω, Lean's
aligned_time gives

    (nπ)² ≤ ‖c‖² (−log δ) T.

For a family of candidate pairs this constrains scaling only with a
uniform coefficient bound. In the matched example the energy difference
survives even at zero noise difference, so no such representation exists.

The joint expectation is an oscillatory reference. Reading it at known
half-periods presupposes a schedule. It does not count completed cycles
or explain how an autonomous observer makes a durable record.

Run atlas/check-hidden-ticks.sh and python3 -B -m unittest atlas.test_hidden_ticks.
