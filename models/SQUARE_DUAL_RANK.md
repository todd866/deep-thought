# A joint lower bound on dimension and precision

Use the [same cone and tolerance](SQUARE_STRAIN.md) with $0<τ≤1/16$. For $n≥3$, the minimum dimension satisfies
$$D=Ω\left(\min\left\{n,\frac{\log n}{τ\log(1/τ)}\right\}\right).$$
For example, at $τ=1/\log n$ and sufficiently large $n$, this raises the lower order from $\log n$ to $(\log n)^2/\log\log n$. The binary construction gives $O((\log n)^2)$ here. The remaining factor of $\log\log n$ is unresolved. The proof uses the entrywise-power rank method for matrices close to the identity. The model-specific step is extracting such a matrix from the isolated-change assumption.

## Two inexpensive representations cannot avoid each other

Write $U$ for the matrix of unit columns. As [derived previously](SQUARE_STRAIN.md#lower-bound-from-a-null-vector), for any selected pair $i,j$ there is a change $E$ to the baseline Gram matrix with $|E_{ij}|≥A=ρ^2/648$ and all other unordered entries at most $216τA$ in absolute value. The diagonal stays zero.

Take $B≥4$ with $τB^2≤1/10000$. Call a column inexpensive if it can be expressed through the other columns with sum of absolute coefficients at most $B$. Fix one such representation for each inexpensive column. Subtracting it from that column produces a null vector $z_i$ with coordinate $i$ equal to one and $‖z_i‖_1≤1+B$.

If the coefficients connecting two inexpensive columns are both at most $1/2$ in magnitude, take $z=z_i±z_j$ with sign opposite to $E_{ij}$. Its $i$ coordinate is at least $1/2$, its $j$ coordinate has the chosen sign and magnitude at least $1/2$, and $‖z‖_1≤2+2B$. Thus the two selected entries contribute at most $-A/2$ to $z^TEz$. All others contribute at most $216τA(2+2B)^2≤1512τAB^2<A/2$. This contradicts positive semidefiniteness of the alternative Gram matrix on the baseline nullspace.

Each inexpensive column has fewer than $2B$ outgoing coefficients above $1/2$ in magnitude. Every unordered pair of inexpensive columns requires at least one such coefficient. If there are $m$ inexpensive columns then $m(m-1)/2≤2Bm$, so $m≤4B+1$.

## From the remaining labels to a rank certificate

Retain $N$ remaining columns. For each $i$ the column $u_i$ lies outside the compact convex set of all combinations of the other columns of coefficient sum in absolute value at most $B$. Project $u_i$ onto that set at $p$. The functional with normal $u_i-p$ is maximized over the set at $p$ by the first-order condition along every segment from $p$. It is strictly larger at $u_i$ and nonnegative there since the set contains zero. Normalize its value at $u_i$ to one. The set contains $±Bu_j$ for every $j≠i$, so the normalized values there imply $|f_i(u_j)|≤1/B$.

The matrix $H_{ij}=f_i(u_j)$ has rank at most $D$. For integer $k≥1$, raise each entry separately to power $k$, giving $F$. Each row evaluates a homogeneous polynomial of degree $k$ in $D$ coordinates. Hence $\operatorname{rank}F≤\binom{D+k-1}{k}$. For the orthogonal projector $P$ onto the column space of $F$, we have $PF=F$ and $‖P‖_F^2=\operatorname{rank}F$. Frobenius Cauchy–Schwarz applied to $\operatorname{tr}(PF)$ works even though $F$ need not be symmetric. With $M=B^{2k}$,
$$\binom{D+k-1}{k}≥\operatorname{rank}F≥\frac{(\operatorname{tr}F)^2}{‖F‖_F^2}≥\frac{NM}{M+N-1}.$$

## Regimes and rounding

Choose $B=1/(100\sqrt τ)$. If $B<4$, $τ$ is bounded below by an absolute positive constant and the [packing bound](SQUARE_PACKING.md#holding-the-signal-and-cone-fixed) suffices. If $n<8B+2$ use the earlier $\min(n/16,1/(5400τ))$ bound, which is linear in $n$ in this case. Otherwise at least $N≥n/2$ columns remain. When $N<B^2$, take $k=1$ to get $D≥N/2$.

In the remaining regime take $k=⌊\log N/(2\log B)⌋≥1$, so $M≤N$ and the rank bound is at least $M/2$. Using $\binom{D+k-1}{k}≤(e(D+k-1)/k)^k$ gives $D≥k(B^2/(2e)-1)$. Since $B≥4$ and $k≥\log N/(4\log B)$ this implies the claimed order. All logarithms are natural.

The [integer calculator](square_dual_rank.py) floors $B$, takes $N=n-4B-1$ when positive and checks powers until $M≥N$. It returns a lower bound, without claiming an optimal choice of parameters. With $n=10^{30}$ and $τ=10^{-8}$, power seven certifies at least 33,750 dimensions versus 18,519 from the earlier projection estimate. The [tests](test_square_dual_rank.py) check the adjacent binomial thresholds using exact arithmetic.

[Lean](SquareDualRank.lean) checks the scalar contradiction, the counting step and the power-rank inequality under their stated bounds. The separation and polynomial arguments are written proofs.
