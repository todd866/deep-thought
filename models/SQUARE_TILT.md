# Which tilted readings can use the same classical record?

Keep [Alice's arbitrary finite measurements](SQUARE_POVM.md) in separate blocks. Bob chooses four real projective axes simultaneously and reports one of four legal answers as a function of his four signs. The following counts refer to **one column** and the specific classical response formula below. They include maps with unused answers.

| Object | Passes at every angle | Total |
|---|---:|---:|
| Subsets of the 16 raw words used as one event | 58,960 | 65,536 |
| Maps to four labelled answers | 277,924,288 | 4,294,967,296 |
| Two independent parity readings, up to change of generators | 31 | 35 |

If each column passes, all joint reply probabilities have a classical simulation and the game score is at most 8/9. Constant strategies attain it. Failed maps require separate analysis. A negative entry in this particular response formula does not prove nonlocality or a higher score.

## A test for each event

Write Bob's axes as zⱼZ+uⱼX with zⱼ²+uⱼ²=1. Let B be a subset of outcome words b with signs ±1. The [flow simulation](SQUARE_BLOCKFLOW.md) supplies a uniform matching computational word w and an independent fair sign R. Give Bob the following conditional probability for event B.

$$16p_B(w,R)=\sum_{b∈B}\prod_j(1+b_j w_j z_j)+R\Big(\prod_j u_j\Big)\sum_{b∈B}\prod_j b_j.$$

The terms sum to 16 over a partition. The first uses precisely Alice's law against a computational measurement. The second uses her law against the all-X product. The [density expansion](SQUARE_CONJUGATE.md) has no other terms surviving Bob's real axes. Consequently this formula recovers the joint laws, provided all entries are nonnegative. At a pure Z site the second term vanishes.

Otherwise put tⱼ=√((1+wⱼzⱼ)/(1−wⱼzⱼ)). Divide by the product of |uⱼ| and minimize over R. Each event needs

$$\sum_{b∈B}\prod_j t_j^{b_j} ≥ d_B,\qquad d_B=|\sum_{b∈B}\prod_j b_j|$$

for every positive vector t. This is necessary and sufficient for the displayed formula to work at all angles, since any positive t is realizable.

## Exact certificates on the four-dimensional cube

Permuting coordinates and reversing individual axes preserves the test. The [classifier](square_tilt.py) partitions the events into 402 symmetry classes. For 353 classes the inequality holds. A zero target is automatic. Otherwise take a multiset of n words from B, with multiplicities mᵦ, whose coordinate sums vanish. Apply arithmetic–geometric mean to the selected monomials divided by their respective multiplicities, repeated with those multiplicities. The event sum is at least

$$n / (\prod_{m_b>0}m_b^{m_b})^{1/n}.$$

The program checks the resulting integer inequality. Three representatives use repeated words. For each of the remaining 49 classes a rational t violates the inequality. [Tests](test_square_tilt.py) convert each witness to physical axes z=(t²−1)/(t²+1), u=2t/(t²+1) and check negativity directly. They check the symmetry classes are disjoint and exhaustive.

For a set S let N(S) count subsets T for which both T and S minus T pass. Compute this on one representative per class. The number of ordered four-answer maps is the sum over all S of N(S)N(complement of S), by grouping the first two answers.

## A simple boundary for two parity readings

Encode signs as bits. If total parity is absent from the span of the two reports, each answer contains both parities equally often. Otherwise each answer is a coset of constant parity. The event test then holds exactly when all four coordinate sums vanish. Sufficiency uses the whole coset in the mean inequality. Necessity follows by moving log t a short distance opposite a nonzero coordinate sum from t=1, where equality holds.

A coordinate is constant on a coset exactly when its singleton bit is in the span. Thus the four exceptional spans each reveal **one individual bit and total parity**. For instance tilt the first site to 3Z/5+4X/5 and use X elsewhere. For w₁=+1, first outcome −1 and total parity opposite R, the formula gives −1/10. A [nonlinear merge](SQUARE_RARE.md) of these two readings yields an advantage.

[Bounding the score directly](SQUARE_AFFINE.md) closes the four exceptions for signed parity replies. The existence of a full classical simulation remains separate.
