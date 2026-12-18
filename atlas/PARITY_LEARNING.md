# Learning when to delay erasure

Take N independent [parity blocks](PARITY_LEDGER.md) with one fixed,
unknown error probability e in [0, 1/2]. At each boundary read the correct
decision D and reset its register without the input or a saved output.
A counter survives between blocks and is erased at the end. The block index
and horizon are supplied by the schedule. We count local Shannon loss under
the true distribution. No physical erasure protocol is assumed.

For the first m blocks use the delayed verifier. When the last symbol Z
arrives, replace (C,D,Q) by (C′,D), with C′ = C + (Q XOR Z). Here C is
the previous count of parity errors and Q the parity before Z. Freeze the
counter after training. For each remaining block use the delayed verifier
if C/m ≤ c, otherwise the immediate one, where c ≈ 0.1985606731 solves
G(c) = 1/2 for the delayed charge G. No policy flag needs storing.

## Pricing the training memory

The counter is independent of the fresh block. Given Q,Z the increment is
known. By determinism the last update costs

    H(C,Q | D,Z,C′) = G(e) + H(C) − H(C′ | D,Z).

Conditioning further on Q leaves exactly H(C), so this costs at most G(e).
The decision reset always costs h(1/4) since D is independent of C′.
Summing and including the final counter reset cancels the count entropies.
The excess over m delayed blocks is precisely

    Σ I(C′; D,Z) ∈ [0, H(C_m)] ⊆ [0, log₂(m+1)].

For the upper bound use H(C′ | D,Z) ≥ H(C) at every step. Each term uses
the count after that block and that block's own D,Z. The counter captures
a dependence visible jointly even though each of D and Z alone is
independent of C′. During deployment the unchanged counter conditions
every update, so the charge is the policy mixture.

## Uniform excess over the known-rate repeated strategy

G is concave because conditional entropy is concave in the joint law
(mixing laws and conditioning on the mixture label can only lower it),
and the law is affine in e. Since G(0) = 0, its chord through c gives
G(e) ≥ e/(2c) below c and G(e) ≤ e/(2c) above c. Monotonicity then bounds
the loss from choosing the wrong side by |C/m − e|/(2c). Binomial variance
bounds the expected absolute error by 1/(2√m). Hence the total excess over
N times the single-block optimum lies between zero and

    m max(0, G(e) − 1/2) + log₂(m+1) + (N−m)/(4c√m).

Taking m = ceil(N^(2/3)) gives O(N^(-1/3)) excess per block uniformly.
This compares against repeating the known-rate single-block strategy.
Optimality among all machines with persistent memory remains open here.

For N = 1000, m = 100 and e = 0.1 the [finite distribution calculation](parity_learning.py)
gives 1.142016 versus 1.140688 bits per block. At e = 0.5 it gives 1.331557
versus 1.311278. Learning can cost more than always merging immediately.

[Lean](ReversibleRead.lean) checks count injectivity for fixed symbols
and the threshold regret inequality assuming the chord bounds.
The entropy and convergence arguments above are analytic.
[Tests](test_parity_learning.py) check the count law and ledger numerically.

[Decision feedback](PARITY_FEEDBACK.md) separates two boundary rules exactly for two three-bit blocks.
