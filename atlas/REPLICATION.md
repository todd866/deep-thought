# Which measurements reveal population size?

[Replication.lean](Replication.lean) applies to every finite solution of
the normalized balanced equations. It requires no common launch, special
energy or stationary subgroup. The population unit here is a block in the
reduced equations. The coupling normalization changes with population size.

## An exact ambiguity

Copy each of n paths k times, in any order. The mean cosine and hence
the forcing coefficient C stay unchanged at every time. Each copy solves
the same equation. Independently reflecting the angle and velocity of a
copy also solves it, since cosine is even and sine odd. Critical energy,
when present, is preserved.

For plain replication, the entire map

    F ↦ meanᵢ F(aᵢ(·), vᵢ(·))

is identical before and after copying. F may inspect every time along
one path. With independent reflections the identity holds for F invariant
under simultaneous reflection of the two histories. A signed mean velocity
can distinguish some reflected copies. Even knowing the entire C trace,
a deterministic size estimator must fail on the original or its double.
This is a loss of multiplicity under normalization. It says nothing about
whether a given population is stable under perturbations of the copies.

## A measurement that distinguishes copies

Let V be the variance of the cosines with divisor n. Let D be the mean
squared cosine difference for a uniformly sampled ordered pair of distinct
members. With n > 1 and V > 0,

    D = 2nV/(n−1),       n = D/(D−2V).

The diagonal contributes zero to the numerator. Excluding self-pairs
changes the denominator. Sampling with replacement would yield 2V at
every size. These are exact expectations. The protocol needs access to
distinct members or an equivalent sampling mechanism beyond the aggregate
trace. It counts members rather than independent patterns. Even if V is
known exactly, adjacent candidate sizes at fixed V predict values separated
by only 2V/[n(n−1)]. When V = 0 both statistics vanish.

For example, the readings −1, 1/3, 1/3, 1 and their doubled list have
identical empirical distributions. The two distinct-pair means differ.
Repeated values must retain their multiplicities in the sampling frame.
[Tests](test_replication.py) enumerate these pairs using rational arithmetic
and check the reflection and zero-variance cases.
