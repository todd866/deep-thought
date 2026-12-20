# Two families of inputs with hidden differences

Consider the 1,000-question model with 501 normal directions and unit
margin. Fix a pattern on the first 900 questions and its opposite.
Allow the last 100 answers to vary independently on either side.
There are 2¹⁰⁰ inputs per side and 2²⁰⁰ distinct cross-pairs.

**At a squared correction cap of 2**, some choice of the pattern forces
at least 400 fixed questions to have direct score 1 throughout both
families. On those same questions, the correction is zero on yes and
two on no. The answers reverse across every pair even though those
direct scores never change.

**At a cap of 2.01**, there is a pattern and a fixed pool of 399 questions.
For every cross-pair at least 357 of them have direct scores differing
by at most 0.2, with the corrections contributing at least 1.8 toward
the required two-unit reversal. The qualifying subset can depend on the
pair. The two cap results need not use the same pattern.

## Why the free answers do not break the proof

The [near-cutoff proof](NEAR_CAP.md) now chooses its pattern and pool
using the question vectors alone, before choosing any context vectors
or corrections. Apply it to the first m questions. For any two suffixes,
extend the pattern by the first suffix and its opposite by the second.
The induced model still realises every m-bit word with the same margin
and cap. The chosen pattern and pool therefore work across every choice
of suffixes.

At m = 900 the sum of the nonnegative quantities Dᵢ + 0.01 over the
pool is at most 9, where Dᵢ is the direct yes score minus the direct no
score. At most 42 terms can exceed 0.21, leaving 357. At the exact
cutoff the [linear relation argument](CAP_RIGIDITY.md) fixes at least
m−d+1 scores individually for every suffix.

These are existence guarantees for a model required to realise all
binary words. A large count alone does not imply that a random pair
will exhibit this behaviour. Equality of selected scores also leaves
other coordinates of the internal state unconstrained by that equality.

[Lean proofs](FreeTail.lean) · [Arithmetic tests](test_free_tail.py)

Run `sh atlas/check-free-tail.sh`, `sh atlas/check-near-cap.sh` and
`sh atlas/check-tests.sh -p test_free_tail.py`.
