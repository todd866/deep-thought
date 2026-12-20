# How much stability do pairwise interactions buy?

For eight bits at unit mean squared norm, the largest open disturbance radius rises from 1/√8 ≈ 0.354 with additive terms to √(2/9) ≈ 0.471 with singles and pairs. This is a factor of 4/3 in radius. The explicit pair construction uses 36 distinct coordinates, compared with eight for the additive construction. The optimisation allows arbitrary output dimension.

## What is held fixed

Let w range uniformly over every n-bit word, n ≥ 1. Encode it as a vector in a real inner product space by summing terms a(S) χ(S,w). Here χ multiplies the signs indexed by S, and a(S) is a fixed vector. Order k means only sets of at most k inputs contribute. This is a restriction on the encoding function. Pairwise forces in a dynamical system do not imply a second-order encoding.

Define E as the mean squared norm of the encoded state. For a family of equal-stiffness displacements it is proportional to mean elastic potential energy. It does not measure heat or work to prepare a state. The [previous packing bound](FINITE_RETURN.md) instead allowed a cube of fixed coordinate range.

Let q be the minimum squared distance between distinct encoded words divided by four. The square root of q is the largest open radius for unambiguous decoding. Balls of that radius have disjoint interiors. Any larger radius admits a shared midpoint of a closest pair. This describes perturbations of the stored vector, not flips to the original input.

## Why the bound depends on order

Sign products for different sets are orthogonal under the uniform average. Thus E equals the sum of squared coefficient norms. Flipping input i reverses exactly the terms containing i. Sum the mean squared changes divided by four over all single flips and each coefficient is counted |S| times. Hence n q ≤ k E.

For even k, also compare each word to its complement. This adds one copy of each odd-order term, leaving the maximum count at k. Therefore (n+1) q ≤ k E. In particular, additive codes satisfy q ≤ E/n and second-order codes satisfy q ≤ 2E/(n+1). The Lean statements allow any common lower bound q for the tested distances, so apply to the global minimum.

## Equality and a failure case

Additive equality follows by using each sign as a coordinate. For pairwise equality, append one fixed positive reference sign. Store the product for every unordered pair of the n+1 signs. Pairs involving the reference carry the individual signs. Two words differing at h positions disagree on exactly h(n+1−h) products. The minimum is n, attained at h = 1 and h = n. Dividing by the number of products gives 2/(n+1). The formal construction uses both orders of each pair and zero diagonal, doubling both squared distance and energy. Dropping the duplicate coordinates leaves the ratio unchanged.

By contrast, the product of all signs reverses on every single flip and stays unchanged on every double flip. For n ≥ 2 it loses distinctions. A large response to individual perturbations alone does not guarantee stable storage.

[Lean](InteractionEnergy.lean) checks the spectral identities, both upper bounds, the pair modes, their energy and the distance formula and lower bound. The radius interpretation and removal of duplicate coordinates are explained above. [Exact tests](test_interaction_energy.py) check the spectrum, pair construction and parity collision. Run sh atlas/check-interaction-energy.sh and python3 -B -m unittest atlas.test_interaction_energy.
