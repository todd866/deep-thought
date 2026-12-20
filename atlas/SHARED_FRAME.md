# Sharing directions across 1,000 questions

In the [simplex model](RANK_SAVINGS.md), 880 normal directions suffice to
keep 90% of the available improvement. The dedicated-axis construction
needed 901. At 880 it retained only 87.9%. Here each charged state saves
the same amount, including the ones outside the main grid.

## The Lean result

[SharedFrame.build](SharedFrame.lean) takes a matrix W with at most 1,000
rows wᵢ and d columns. Assume W is nonexpanding, each row has squared norm
7/8 and distinct rows have absolute inner product at most 1/50. It gives a
model in d+1 normal dimensions. For γ positive and 0 < δ ≤ 2γ, the mixed
cost is at most n(2γ − 0.9δ).

Write α = 999/1000 and t = 211/200. Question i has vector (1/1000, αwᵢ).
The single-no context j uses (1000(γ + αtδ/50), −tδwⱼ).
Its direct score on i is

    γ − αtδ (⟨wᵢ,wⱼ⟩ − 1/50).

Every yes reaches at least γ. Each no saves αt(7/8 − 1/50)δ from the
collapsed cost of 2γ. The mixed derivative corrects the no to −γ. Other
contexts use zero in place of wⱼ and receive corrections on their no entries.
The first coordinate supplies the common positive offset. Its magnitude
is allowed by the model because the objective charges only mixed terms.
A budget on the full Hessian would be a different problem.

## Finite construction of W

[CollectiveBound.thousand](CollectiveBound.lean) proves the 880-direction
result with no matrix assumptions left. Its hypotheses are 0 ≤ δ ≤ 2γ.
[LineBases](LineBases.lean) constructs the grid bases and proves their
overlap bound. [WalshEight](WalshEight.lean) and [GridFrame](GridFrame.lean)
establish the tensor identities. The final proof adds the diagonal block,
reindexes the finite sets and derives contraction from column orthogonality.

1. On residues modulo 11 let Hᵢⱼ = χ(j−i) − [i=j], where χ is 0 at zero,
   +1 on nonzero squares and −1 otherwise. Its row sums are −1 and
   HHᵀ = 12I−J for the all-ones matrix J. Set c = (√12−1)/11.
   Then 11c²+2c = 1, so U = (H−cJ)/√12 is orthogonal. Its entries have
   magnitude at most (1+c)/√12 with c < 1/4.
2. For each slope s from 0 through 7, partition the 121 grid points by
   y−sx modulo 11. On each line place all eleven rows of U in x order,
   extended by zero off that line. This gives an orthonormal basis Bₛ.
   Two lines of different slopes intersect once, so any cross-basis dot
   product has magnitude at most (5/4)²/12.
3. Take the eight rows qₛ of the order-eight Walsh matrix after deleting
   its constant column and dividing by √8. These seven columns are
   orthonormal. The row Gram matrix is I−J/8.
4. Use every tensor row qₛ ⊗ b for b in Bₛ. This gives 968 rows in 847
   dimensions. The columns are orthonormal because the sum of the outer
   products is Σₛ (qₛ qₛᵀ) ⊗ I₁₂₁ = I₈₄₇, treating qₛ as a column here.
   Row norms squared are 7/8. Different rows within a slope are orthogonal.
   Across slopes the absolute dot product is at most (5/4)²/96 < 1/50.
5. Append a disjoint diagonal block √(7/8) I₃₂. This preserves contraction
   and both row bounds. W now has 1,000 rows and 879 columns. The extra
   common coordinate brings the total to 880.

Run `sh atlas/check-collective-bound.sh` for the end-to-end proof and
axiom audit. Run `sh atlas/check-grid-frame.sh` for individual component
audits and `sh atlas/check-tests.sh -p test_shared_lines.py` for independent
finite checks. The exact minimum for 90% remains between 810 and 880 inclusive.
