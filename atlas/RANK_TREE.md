# Seven binary questions can distinguish exactly 112 of 144 phase pairs

Two banks each hold one of twelve levels. Each adaptive comparison
splits the remaining levels of one bank. A leaf can represent one
chosen program. The choice of bank and split can depend on earlier
answers. Within this model a seven-comparison tree can distinguish
at most 112 programs, even when the encoder chooses the occupied cells.
Eight comparisons recover the [128-program code](PULSE_RANK.md).

## Where sixteen potential answers go

The first four balanced questions, two per bank, leave sixteen 3 × 3
rectangles. In each rectangle split the rows into one and two. The
single row can supply only three distinct cells. The two remaining
questions on the other branch can separate four cells. This gives
seven leaves per rectangle, or 112 overall.

To exclude better unbalanced strategies, Lean proves a more general
bound. For a rectangle of widths a and b with n questions, choose
nonnegative integers p and q with p + q = n + 1. If either width is
at least half its corresponding power of two, the leaf count is at most

    2^n − max(0, 2^p − a) max(0, 2^q − b).

Taking p = q = 4 gives 128 − 4 × 4. The proof uses induction on
splits and an area bound for narrow subrectangles.

## Scope

The Tree proposition counts leaves of nonempty rectangular splits.
Uninformative questions can be dropped. Every threshold test on one
coordinate makes such a split. The upper bound also applies to a sparse
codebook since a successful leaf can contain at most one selected cell.
The 112-leaf witness permits a freely chosen codebook. It does not
claim 112 for any particular subset of the grid.

The eight-comparison theorem composes two [robust searches](RANK_SEARCH.md)
for the original quotient and remainder encoding. It inherits the full
noise margin and stable-level assumption. The lower bound concerns binary
questions about one bank at a time. A question combining both banks can
partition the grid differently. No thermodynamic cost is inferred.

[Six Lean theorems](RankTree.lean) · Run `atlas/check-rank-tree.sh`.
