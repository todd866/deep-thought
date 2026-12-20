# How many answers can vary independently behind fixed scores?

In the 1,000-question model with 501 normal directions, **499 independent
answers** can vary through all 2⁴⁹⁹ combinations while their direct
scores stay unchanged. This is the largest guarantee valid for every
model at the interaction cutoff.

Earlier [paired examples](FREE_TAIL.md) showed many answers reversing
together. A single switch could reverse them all. Here every assignment
on a fixed set of questions occurs. Other answers may change along with
it. Independence means freedom to assign bits, with no probability law
assumed.

## Exact statement

Every binary word x must be realised with margin γ > 0. Its score on
question i is uᵢ · vₓ − ‖hᵢₓ‖², with squared correction at most 2γ.
For 1 ≤ d ≤ n there is a fixed set S of n−d questions and one full
word per assignment on S. Each selected word extends its assignment.
On every question in S the direct score is γ for every selected word.
The squared correction is zero on yes and 2γ on no.

The selection can be made using the question vectors alone. In fact
the direct scores agree on every question participating in any linear
dependence. If every question participates and the full list of direct
scores uniquely determines v, all the selected words share one direct
context vector. In general other scores may reveal the assignment.
The complete representation includes the interactions.

## Proof

Start with no prescribed coefficients in a linear relation among the
question vectors. As long as more than d coordinates remain free,
those remaining vectors admit their own nonzero relation. Adding a
multiple of it sets one further coefficient to any desired value
without disturbing the earlier ones. This gives n−d independent choices.

Set those coefficients to ±1 according to the requested bits. One can
also avoid zeros on every coordinate that participates in a dependence.
Combine relations to cover all those coordinates, then add a sufficiently
large multiple of the prescribed relation, avoiding finitely many
cancellations. Reading signs gives a full word. The [cutoff equality
argument](CAP_RIGIDITY.md) forces the claimed scores on the support.

## Why one more independent bit is impossible to guarantee

Give d−1 questions dedicated axes. Their direct scores are 2γ on yes
and −γ on no. The remaining n−d+1 questions share an axis whose direct
score is γ unless all of them answer yes, when it rises to 2γ.
Subtract 2γ on each no and zero on each yes. All margins hold.

No dedicated question can change answer with its direct score fixed.
The entire shared group cannot do so independently either, because
the all-yes assignment changes their common score. This proves the
upper limit even if the fixed scores may be chosen arbitrarily.

[Lean proofs](IndependentCube.lean) · [Rational checks](test_independent_cube.py)

Run `sh atlas/check-independent-cube.sh` and
`sh atlas/check-tests.sh -p test_independent_cube.py`.
