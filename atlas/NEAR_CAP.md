# Hidden distinctions survive slack in the interaction cap

Take 1,000 independent binary questions, 501 normal directions and
unit margin. Allow squared corrections up to 2.01 per answer.

There must be a pair of complementary words for which **at least 452
questions** each have a direct score change of at most 0.2 in absolute
value. On each of those questions the change in the squared correction
contributes at least 1.8 toward the required reversal of 2.

This compares the contributions to the required margin. The actual
score reversal may exceed 2. The statement applies to every realisation
of the full table, including unrestricted interactions. It guarantees
one pair, with no claim about a typical pair.

## General bound

Write Dᵢ for the direct score on the yes word minus that on the no word,
and Cᵢ for the squared correction on the no word minus that on the yes
word. The two words are complementary, so the orientation depends on i.
At margin γ and cap 2γ+ε with ε ≥ 0, Dᵢ ≥ −ε and Dᵢ+Cᵢ ≥ 2γ.

For d ≤ n, some complementary pair and some set S of n−d questions obey

    Σ_S (Dᵢ + ε) ≤ nε
    Σ_S |Dᵢ| ≤ (2n−d)ε
    Σ_S Cᵢ ≥ 2γ(n−d) − dε.

In the example the first sum is at most 10. Every Dᵢ above 0.2 uses
more than 0.21, so at most 47 of the 499 questions can exceed that
threshold. The remaining 452 satisfy both bounds. This count is a
guarantee and may admit improvement. At ε = 0 the [exact cutoff
theorem](CAP_RIGIDITY.md) gives one more simultaneous tie.

## Geometry of the proof

Intersect the cube [−1,1]ⁿ with the linear relations among the n
question vectors. Choose a point z with as many coordinates at ±1
as possible. If more than d coordinates are interior, a nonzero
relation supported there lets us move until another face is reached.
That contradicts maximality.

Request yes where zᵢ is positive and compare with the opposite word.
The relation gives Σ |zᵢ| Dᵢ = 0. On n−d selected boundary coordinates
the weights equal one. Each of the d other terms is at least −ε.
This gives the first bound, and the margin inequalities give the rest.

[Lean proofs](NearCap.lean) · [Rational witness tests](test_near_cap.py)

Run `sh atlas/check-near-cap.sh` and `sh atlas/check-tests.sh -p test_near_cap.py`.
