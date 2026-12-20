# What a clock restores to a phase record

Replace the random rotations in [network phase recovery](PHASE_INCIDENCE.md) by fixed rotations repeated each tick. The initial phase z sits at vertex a. Every other vertex starts at 1. Write ρᵥ for the product of outgoing edge rotations divided by the product of incoming rotations at vertex v. At tick k the local phase is its starting value times ρᵥᵏ.

## Three observations of the same trajectory

* Multiply all vertex readings at any one tick. The result is exactly z.
* Keep only long-run averages of individual Fourier modes on proper subsets. Under the condition below, every nonconstant such mode averages to zero for every z.
* Keep two consecutive readings x and y at the starting vertex and the first tick index k. Then z = x/(y/x)ᵏ, even without knowing the edge rotations.

The last identity is `twoSamples`. Without a time origin, delaying the local trajectory by d ticks agrees for all subsequent readings with changing z to zρₐᵈ (`unknownStart`). This ambiguity is nontrivial when ρₐᵈ differs from 1. Ordered records and averages support different inferences. The assumed tick index is external to this model.

## Sharp condition for averages

Give each vertex an integer weight mᵥ. Multiply the phases raised to their weights. At tick k this gives z raised to mₐ times Rᵏ, where

    R = ∏ over edges e of gₑ ^ (m_source(e) − m_target(e)).

The necessary and sufficient condition is that R = 1 only for constant weights. Lean proves this equivalence for bounded partial sums of all nonzero weight vectors omitting at least one vertex (`boundedIff`). For N positive and R ≠ 1 the mean has magnitude at most 2/(N |1−R|) by `finiteBound`. The bound applies separately to each mode. Near resonance can delay cancellation. If the condition fails, subtract one vertex's weight from all weights. The theorem `obstruction` chooses that vertex so the resulting stationary mode omits it and retains a nonzero power of z. That power may identify several phases.

## Primes and cycles

On a connected graph, multiplicative independence of the edge rotations suffices. Only relations among differences of vertex weights matter. On a directed cycle a common rotation added to every edge cancels at every vertex (`cycleOffset`).

For example take edge turns per tick (0, √2, √3) on a directed triangle. A resonance would make an integer combination of √2 and √3 an integer. If both coefficients are nonzero, squaring would make √6 rational. If only one is nonzero, it would make the corresponding square root rational. Thus all vertex weights must be equal. This paper example needs no prime-log frequencies and one edge is stationary. On the same triangle, turns (0, α, 2α) give a stationary mode (1, 0, 2) even for irrational α. These examples are algebraic applications of the formal criterion.

The cancellation result concerns fixed Fourier averages. It gives neither independent samples nor pointwise invisibility of the initial phase.

[Lean proofs](PhaseFrequency.lean) · [Numerical checks](test_phase_frequency.py)

Run `sh atlas/check-phase-frequency.sh` and `python3 -B -m unittest atlas.test_phase_frequency`.
