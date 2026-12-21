# Reversible at every finite stage, hidden information in the limit

Let x be a one-sided sequence of phases in turns, each modulo one.
At stage n, replace the first n coordinates by local comparisons

    yᵢ = xᵢ − 2 xᵢ₊₁   for i < n.

Keep xᵢ unchanged thereafter. Thus all stages act on the same infinite
product of circles. To recover the first d = n+1 phases one needs only
the first n comparisons and the absolute phase xₙ.

## What survives at the boundary

Each stage is a homeomorphism. Passing from one stage to the next
applies just one invertible shear. In the product topology every fixed
coordinate stabilises, and the limiting map reports all comparisons.
Every record admits every possible first phase. Even prescribing that
phase leaves a space of solutions homeomorphic to Cantor space.

To see the source of the freedom, solve 2 xᵢ₊₁ = xᵢ − yᵢ.
Every step has precisely two roots separated by half a turn. Choosing
either root is always compatible with continuing indefinitely. Each
finite output coordinate of this construction depends on finitely many
choices. Compactness and the Hausdorff property turn the continuous
bijection for a fixed record and first phase into a homeomorphism.
The Cantor statement concerns this slice. It does not identify the entire
fibre with Cantor space.

The observation protocol matters. At every finite stage there is an
absolute phase at the end. The limit has none. Accumulating and keeping
all earlier absolute readings would give a different experiment. The
theorem is about an observation map. No law of irreversible evolution
or physical loss of the underlying state is assumed or derived.

## How this becomes measurable before the limit

If every reading including the anchor can err by ε turns, the possible
first phases form exactly the closed circular ball around the decoded
phase with radius (2^d − 1) ε. Reconstructing backwards gives the upper
bound. A common shift of all readings realises every point in the ball.

| Phases d | Error per reading at which every first phase fits |
|---:|---:|
| 2 | 60° |
| 8 | 0.705882° |
| 16 | 0.00274662° |
| 32 | 0.00000004191° |

At fixed error 0.01°, 14 phases leave some first phases excluded and
15 make every first phase possible. This is a worst-case compatibility
claim for unknown interior phases. A probability distribution, independent
noise assumptions or additional dynamical constraints could change inference.

Unlike increasing the harmonic order in [NoiseCliff](NOISE_CLIFF.md),
the largest local multiplier stays two. Composition still gives exponential
amplification. Neither dimension alone nor noise alone explains the result.

## Evidence

BoundaryPhase.lean proves finite reversibility, pointwise convergence,
the exact feasible set and the topology of the limiting ambiguity.
Run atlas/check-boundary-phase.sh for the 14-statement axiom audit and
python3 -B -m unittest atlas/test_boundary_phase.py for exact rational
checks. The numerical checks cover 1,296 finite inputs, the half-turn
boundary through 100 phases, and all 1,024 ten-step branch choices.
No claim of historical novelty is made.
