# How close to one half with imperfect access?

Use the normalised difference labels P,Q of the [four-qubit veto](SQUARE_RIGID.md), allowing arbitrary hidden systems. Suppose their trace distance is at most e on every pair and on T=BCD, and at least q on each triple containing A. All errors refer to distances divided by the nonzero full visible distance. Write $c=1-q^2+3e^2/2$.

For $0≤e<1/8$, let z₀ be the nonnegative upper root of

$$(1/8-e)z^2-4\sqrt{6c}\,z-6c-4\sqrt{2c}=0.$$

Each label has purity at most

$$\min\{1,\ (1+(2z₀+e+4\sqrt{2c})^2)/2\}.$$

At $e=10^{-4}$ and $q=1-10^{-8}$ this is below 0.521. These are illustrative tolerances. The bound becomes uninformative for appreciable error. It supplies a quantitative limit at the exact pattern, without asserting an optimal rate.

## Control the mismatch on the winning groups

Use the spin flip bar and set $Δ=P-Q$, $R=(P+\bar Q)/2$, $Z=P-\bar Q$, $z=\|Z\|_2$, where the 2-norm is Hilbert–Schmidt. On any winning triple S, expansion gives

$$Tr(R_S\bar R_S)+\|Z_S\|_2^2/4
=Tr(P_S Q_S)+\|(Δ_S+\bar Δ_S)/2\|_2^2/2≤c.$$

The [overlap bound](SQUARE_SHADOW.md) gives the first term at most $1-q^2$. The even part of the traceless difference consists only of weight-two terms. Each pair difference has squared norm at most $2e^2$. Lifting it to three sites by tensoring with $I/2$ halves that squared norm, and the three weight-two components are orthogonal.

Write $h=Tr(R\bar R)$. Then $h≤2c$ since discarding one qubit reduces overlap by at most a factor of two. Indeed for a pure projector its Schmidt decomposition and Cauchy–Schwarz bound it above by twice its reduction tensored with the identity. Extend by mixing and trace against the other state. Let l be the norm of the part of Z missing at least one site of T. The three orthogonal projections onto strings missing the respective sites are diagonal in the same Pauli basis. Their squared norms sum to at least $l^2$, so $l^2≤\sum_S\|Z_S\|_2^2/2≤6c$.

## Quantify the cancellation

Let $Y=\bar Z^2$, $L=E_B+E_C+E_D-Id$, with the replacement maps from the exact proof. Then $0≤Y≤4\bar R$ by $(X-W)^2≤2(X^2+W^2)$ for Hermitian matrices and the density matrix bound $X^2≤X$. Therefore $Tr(RL(Y))≤6c$ by dropping the negative term and using the three remaining triple overlaps.

The identity contributes $z^2/8$. Bound the other terms as follows.

* For odd strings the odd part of R is half the odd part of Δ. Only singles and the T-only triple have nonzero multiplier. The A single contributes at most $e^2/4$ to the squared norm of the odd part of L(R), from lifting by $I/8$, dividing by two and multiplying by two. The T terms together contribute at most $e^2/4$ by lifting with $I/2$ and dividing by two. Thus the absolute pairing with Y is at most $e z^2$ since $\|Y\|_2≤Tr(Y)=z^2$.
* For even nonidentity strings only terms involving A survive L, with multiplier of absolute value one. Put $O=Z-\bar Z$ and project it onto terms acting trivially on A to obtain U. All other terms of O are odd and miss at least one T site. Hence $\|O-U\|_2≤2l$ and $\|O^2-U^2\|_2≤8zl$ by factoring the difference into two ordered products and using $\|O\|_2,\|U\|_2≤2z$. The even part of Y is $(O^2+Z\bar Z+\bar Z Z)/2$. Each cross product has norm at most $4\sqrt h$. Expand $Z\bar Z$ into four products of density matrices X,W, use $\|XW\|_2^2≤Tr(XW)$ and sum the square roots by Cauchy–Schwarz. The four overlaps sum to $4h$. Since $U^2$ acts trivially on A and $\|R\|_2≤1$, this pairing costs at most $4zl+4\sqrt h$.

Together these inequalities give $z≤z₀$.

## Convert the mismatch into a purity bound

For either label let λ be its largest eigenvalue and p a corresponding pure projector. The [odd-weight identity](SQUARE_SPIN.md) before setting overlaps to zero gives $\sum_i Tr(p_{-i}\bar p_{-i})=2Tr(p\bar p)$, summing over all four omitted sites. The residual for each site in that calculation is minus four times its overlap, and the full residual is minus eight times the full overlap. Thus $λ^2 Tr(p_T\bar p_T)≤8h$ by positivity and the definition of R.

In the eigenbasis of $p_T$, at most two outcomes have nonzero probability under that state. The sum of the smaller probabilities for the two states on each outcome is at most $\sqrt{2Tr(p_T\bar p_T)}$ by Cauchy–Schwarz. Hence the trace distance between $p_T$ and its flip is at least one minus that quantity. Mixing the remaining weight $1-λ$ can lower the label's T distance from its flip to no less than $2λ-1-4\sqrt h$. Conversely this distance is at most $e+2z$ by the triangle inequality, contraction under partial trace and $\|Z\|_1≤4z$. The same estimate holds for Q. Bounding purity by $λ^2+(1-λ)^2$ for $λ≥1/2$ and by λ otherwise proves the claim.

## Why a positive correction is necessary

Bias the two basis vectors in each [sign space](SQUARE_HIDDEN.md) to weights $(1+e)/2,(1-e)/2$ in order of ZZII eigenvalue (+1 first, reversing the hidden-bit order for the minus label). The triples still decode perfectly because their generators are unchanged. The basis index is the eigenbit of ZZII. In the difference, the extra terms are e times ZZII multiplied by each of the four original sign-sensitive strings. Two terms lie on winning triples and two on BCD. Thus pairs remain private. BCD has distance exactly e, since it can measure the product of ZZII with ZIZZ and the triangle inequality bounds the change by e. Each purity is $(1+e^2)/2$.

[Exact checks](test_square_stability.py) verify the rational example, the biased code and the overlap identity on nonideal inputs. The proof is written. The gap between the upper and lower rates remains open.

[The one-leak theorem](SQUARE_LEAK.md) proves that the biased construction is optimal when the pairs remain private and the winning triples retain full advantage.
