# Can a different plane on every trial explain the data?

Pool the [six binary controls](SQUARE_VOLUME.md) into the triple CHSH experiment. The Bell expression already appears in [Self-testing of Pauli observables for device-independent entanglement certification, Eq. 8](https://arxiv.org/pdf/1801.10446#page=3). Here the question is narrower. Under a qubit measurement model, can a sequence of changing planar frames account for the score?

## Protocol

Fresh independent randomness selects one of three unordered pairs of axes and one of two signs uniformly. Alice learns the pair and sign. Bob learns only a uniformly sampled member of the pair. They return one sign each with no communication. The required product is positive on the first member and the selected sign on the second. This is the binary menu experiment with the constant column removed and known signs absorbed into Alice's answer. No trials are discarded. In particular a missing result counts as a loss.

Condition on the past and any shared preparation before the draw. Bob has three projective qubit observables along unit Bloch vectors. The state, axes and Alice's measurements can change between rounds. The frame must be independent of the current draw, and Bob must implement the same observable for a given index regardless of Alice's input. Alice can use any binary quantum measurement. The score tests the model of planar frames. It cannot establish the dimension of spacetime or distinguish every implementation of the correlations.

## Sharp planar bound

For a pair with dot product $r$, the two sums of correlations are bounded by $\sqrt{2±2r}$. This follows from the operator norm of the sum or difference of Bob's two Pauli observables and the unit norm bound on Alice's observable. A Bell pair with Alice measuring the transposed normalized sums and differences attains both. Averaging the two bounds gives $f(r^2)=\sqrt{1+\sqrt{1-r^2}}$.

Let $u$ be the mean of the three squared dot products. The success probability is at most $1/2+f(u)/4$ by concavity. A planar Gram matrix has trace three and rank at most two, hence $\operatorname{tr}(G^2)≥9/2$. Since this trace is $3+6u$, we have $u≥1/4$. A planar trine attains the bound. Orthogonal axes attain the general ceiling.

| Frame | Maximum win probability |
|---|---:|
| Planar, even with drift | $(5+\sqrt3)/8$ ≈ 84.151% |
| Orthogonal | $(2+\sqrt2)/4$ ≈ 85.355% |

A leaked pair invalidates this comparison. Bob could align just the requested pair orthogonally in a fixed plane and reach the second row on every pair.

## A fixed-horizon test

Choose **one** design before collecting data. Reject the all-planar model at or above the stated win count. Each power calculation assumes the ideal orthogonal correlations multiplied by a common visibility on every round. Visibility describes correlation attenuation, not a per-gate error rate.

| Trials | Wins | False positive bound | Visibility | Power lower bound |
|---:|---:|---:|---:|---:|
| 8,000 | 6,787 | 4.72% | 100% | 90.70% |
| 16,000 | 13,542 | 4.66% | 99% | 90.31% |

For the null, each conditional win probability is at most 0.841507. Couple sequentially using fresh uniform variables for the conditional Bernoulli laws. Counting successes against that common upper threshold dominates the actual count pathwise. The reverse comparison with probabilities 0.853553 and 0.850017 gives the two power bounds. The [calculator](square_drift.py) sums binomial tails with exact integers and [tests](test_square_drift.py) check the outward rounding. The guarantees do not cover choosing a horizon after inspecting results. With 99% visibility the 8,000-trial design has about 67% power. At visibility at or below $(1+\sqrt3)/(2\sqrt2)$ the attenuated orthogonal mean itself fits the planar ceiling.

## What survives averaging?

For each frame, $\det G ≥ 1-3u-2u^{3/2} ≥ 1-4u$ when $u≤1/4$ by the arithmetic and geometric means of squared dot products. For larger $u$ use nonnegativity. Applying concavity across frames and inverting the score bound yields, for mean conditional success $p≥3/4$,

$$
\operatorname{mean}(\det G) ≥ \max(0,4((4p-2)^2-1)^2-3).
$$

This lower bound on mean squared volume also bounds the fraction of full-rank frames from below because each determinant is at most one. It requires a population bound on $p$. The raw observed proportion cannot be substituted with a confidence guarantee. The fixed-horizon test above addresses the all-planar null only.

[Pair-only cues](SQUARE_CUE.md) quantify exactly how the planar ceiling changes when the players receive partial information about the pair and Bob keeps one plane across cues.
