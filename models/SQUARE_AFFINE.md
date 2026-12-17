# Failure of a classical response formula can leave the game value unchanged

All four [exceptional reports](SQUARE_TILT.md) still obey the **8/9 magic-square ceiling**, even if both players replan. This bounds the game score. Whether the entire answer law always has a classical model is a separate question.

Take m ≥ 3 [quarter-turn pairs](SQUARE_CONJUGATE.md) with sign probabilities (1+c∏sⱼ)/2ᵐ, |c| ≤ 1. Alice makes arbitrary finite-outcome measurements simultaneously in two nonempty blocks, then processes their results freely. Bob measures each qubit along any real projective axis chosen by column. Each of his three reply signs is a fixed sign times a product of any subset of readings, with the column product required to be −1. This includes constant replies. Allow shared randomness independent of questions. No communication or additional shared entanglement is supplied.

The optimum is 8/9. With a timely sign sent between Alice's blocks, at |c|=1 the [conditional rotation](SQUARE_ACCESS.md) reaches at least (7+√2)/9 using the same Bob menu. Alice can use complex effects, including Y products of odd weight. For the four-pair split 12 and 34 real measurements suffice for this advantage. [Nonlinear processing](SQUARE_RARE.md) beats the ceiling by 1/720.

## Two simultaneous records

It suffices to bound c=±1 by convexity. Absorb the sign into the transverse convention. Write W for the uniform computational word of signs, R for Bob's all-X product and P for the corresponding Alice observable ±Y⊗⋯⊗Y. In normalized trace, a correlation against a computational parity is evaluated on Alice by the same Z product, and against R by P. The [density expansion](SQUARE_CONJUGATE.md) gives this directly. Apart from diagonal terms only the all-X product survives on Bob's real axes.

For each row the [finite-outcome flow](SQUARE_POVM.md) realizes Alice's answer jointly with independent uniform W,R, matching both her answer law against W and her answer law against R. To extend that proof to any block size, decompose each Alice block into two-dimensional sectors spanned by a computational string and its complement. These sector projections preserve the diagonal operators and P. Each sector label is determined by W. Conditional on the labels, the two remaining bits are independent fair signs. In each sector the block Y product interchanges the basis states up to phases, so a diagonal phase change makes it logical X and preserves logical Z. The flow applies verbatim and uses R fair in every sector. Thus the same hidden variables work for all rows, with independent local tapes. This construction only needs to match the two separate records.

## Reduce Bob's columns

Score the sum of the nine expected products at the intersections. A bound of 7 gives win probability (9+7)/18. Work with fixed shared randomness. Relabel local outcomes and absorb signs into the replies or the transverse coefficient so axis magnitudes zⱼ,uⱼ are nonnegative, with zⱼ²+uⱼ²=1. For a subset S write z(S),u(S) for the corresponding products. On any group of at least two sites z(S)+u(S) ≤ 1 by Cauchy–Schwarz on the first two factors.

The three subset masks in a column XOR to zero. A proper subset contributes the parity of W on it multiplied by z(S). The full mask contributes z(all) times the full word parity and a signed u(all) times R. The following are convex decompositions of the three **score terms**. Each ordinary column is a legal deterministic function of W alone or R alone after fixing extra random coins.

* Without the full mask, flip each word bit independently with retained mean zⱼ and compute the stated parities.
* With two full masks and one constant, mix full word parity, signed R and a fair coin with weights z(all), u(all) and the remainder. Reuse that value for both full masks.
* With one full mask the other two split the sites into nonempty groups I,J. Write x=z(I), y=z(J). If both groups have size at least two, use independent flags of probabilities x,y. Report the corresponding word parities for active groups and independent fair signs elsewhere, with the third sign their product before the fixed reply signs. When both flags are off replace that product by a noisy signed R, keeping the first sign fair and setting the second accordingly. This supplies any transverse coefficient up to (1−x)(1−y) ≥ u(all).
* Otherwise let I be the singleton j. With probability y use the J word parity and the singleton word bit with an independent flip retaining mean x, then their product. With probability 1−y use the three score targets **xWⱼ, 0, tR** up to signs and permutation, where t=u(all)/(1−y). Omit a zero-weight branch. Since J has at least two sites, t ≤ uⱼ and x²+t² ≤ 1. This last branch is a formal score functional. It need not give a valid response distribution.

## Bound the exceptional branch

Expand the mixtures independently across columns. With no exceptional branch the shared records give a [classical strategy](SquareLocal.lean). With two or more, each such column contributes at most x+t ≤ √2 and the total is at most 3+2√2 < 7.

With one exceptional branch, use the shared records to compare its two weighted targets with the other columns. Each ordinary cell is a signed word parity or a signed constant or R. This follows from the specific coin constructions above. In a weighted row, if the product of the two ordinary targets differs from the exceptional target sign on half or more of the records, row parity forces a disagreement there. Even the cheapest disagreement loses twice that row's weight. This removes at least the whole weight on average, leaving total at most 6+max(x,t) ≤ 7.

Otherwise both target identities hold everywhere, since distinct signed parities disagree on at least half the records. One column must depend on W and the other on R. In the singleton row their targets are ±Wⱼ and a constant. In the transverse row they are a constant and ±R. Column parity therefore forces the zero-weight row to predict **both ±Wⱼ and ±R**. These predictions are two signs from one Alice measurement. For each effect E and its predicted signs a,b, their contribution uses E against aZⱼ+bP up to fixed signs. The operator squares to 2I by anticommutation. Summing and normalizing the traces bounds the two correlations together by √2. The whole score is at most 4+x+t+√2 ≤ 4+2√2 < 7.

Constant classical play attains 7. The [coefficient check](square_affine.py) and [tests](test_square_affine.py) reconstruct all legal mask triples through six pairs on selected rational axes and verify the forced row. The general proof is written mathematics.
