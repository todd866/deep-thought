# Five vertices and the ordered case at every size

In the [uniform complete cue game](SQUARE_CLIQUE.md), five center lines at 36° intervals attain the exact optimum **84.28314%**. No choice of rotating planes can improve it. The regular polygon also optimizes the ordered sign class with nonnegative rounded overlaps for any $n≥3$. The [six-vertex calculation](SQUARE_HEXAGON.md) handles the exceptional classes at the next size.

Use the same rounded settings, $h(z)=(1+\sqrt{(1+z)/2})/2$, and normalized edge score $p=1/2+F\sqrt2/4$. Write
$$
T_n=\frac1{n-1}\sum_{j=1}^{n-1}h(\sin(πj/n)).
$$
The [polygon construction](SQUARE_CLIQUE.md#realization-and-calibration) attains this mean normalized score. For $n=5$ we have $T_5>0.9696$.

## Eliminate exceptional signs at five vertices

If any edge has normalized score at most $h(0)$, use the [second moment estimate](SQUARE_CLIQUE.md#a-common-estimate-for-all-sizes) on the other nine. The sum of squared directed dot products is at most $25/2$ over those 18 incidences. Thus the mean score is at most $(h(0)+9h(5/6))/10<0.9663$.

Otherwise every rounded overlap $z_{ij}$ is positive. A triangle with negative product of the orientation signs costs at least $3/64$ in summed normalized score by the [normal penalty](SQUARE_CLIQUE.md#a-stronger-four-vertex-estimate). This gives mean at most $h(\sqrt{5/8})-3/640<0.9685$.

We can therefore switch to a skew sign matrix $S$ with first row positive off the diagonal. If its tournament is unordered it contains a directed triangle, necessarily away from the first vertex. The principal four-by-four minor adding that first vertex has determinant nine. Indeed the determinant on $a<b<c<d$ is
$$
(S_{ab}S_{cd}-S_{ac}S_{bd}+S_{ad}S_{bc})^2.
$$
The directed triangle makes all three signed terms agree. Each other principal minor of order four is at least one. The sum is at least 13.

The real skew matrix has eigenvalues $0,±i\sqrt x,±i\sqrt y$ with $x≥y≥0$. Its characteristic polynomial is $t^5+(x+y)t^3+xy t$. Expanding by the diagonal choices of $t$ shows these coefficients are the sums of the principal minors of orders two and four. Hence $x+y=10$, $xy≥13$ and $x≤5+\sqrt{12}$. The matrix bound $2\sum_{i<j}z_{ij}≤5‖S‖_{\rm op}$ gives $F≤h(\sqrt{5+\sqrt{12}}/4)<0.9647$. This leaves only the ordered case. Each decimal comparison follows by squaring positive radicals, using $\sin(π/5)=\sqrt{10-2\sqrt5}/4$ and $\sin(2π/5)=\sqrt{10+2\sqrt5}/4$.

## Ordered signs at arbitrary size

After switching and relabeling, all signs above the diagonal are positive. Put $s_j=\sin(πj/n)$ and $a_j=h'(s_j)=1/(8\sqrt{(1+s_j)/2})$. The tangent at $s_j$ dominates $h(z)$ for $z≥0$. It also dominates $h(0)$ at zero, but for negative $z$ the clipped edge bound alone is insufficient. We therefore first prove the claim for **positive rounded overlaps**.

Use the skew matrix $A$ with upper entries $a_{j-i}$ for $i<j$. Since $a_{n-j}=a_j$, it acts by convolution with a sign reversal at the wrap. For each odd $k$ modulo $2n$, the vector with entries $\exp(iπkr/n)$, $r=0,…,n-1$, has eigenvalue
$$
i\sum_{j=1}^{n-1}a_j\sin(kπj/n).
$$
The cosine terms cancel by pairing $j$ and $n-j$. These vectors are an orthogonal basis. The largest magnitude occurs at $k=±1$.

To see this, write $8a_j=1+e_j$, where $0≤e_j≤\sqrt2-1$. For $3≤k≤n$ odd, the unweighted sine sum is $\cot(kπ/(2n))$ by the geometric series, and all other modes follow by conjugation. Its absolute value plus the possible correction is at most $2n/(3π)+(n-1)(\sqrt2-1)$. For $n≥4$ this is below $2n/π-π/(2n)≤\cot(π/(2n))$, since $4/(3π)>\sqrt2-1>π/8$ and $\cot x≥1/x-x$ for these angles. For $n=3$ the remaining mode vanishes. All corrections at $k=1$ are nonnegative.

The weighted matrix estimate now gives
$$
2\sum_{i<j} a_{j-i}z_{ij}≤n‖A‖_{\rm op}
=n\sum_{j=1}^{n-1}a_js_j=2\sum_{i<j}a_{j-i}s_{j-i}.
$$
The last equality uses symmetry under $j↔n-j$. Summing the tangents proves the desired bound whenever the rounded overlaps are nonnegative.

## Scope of verification

[Lean](SquareTournament.lean) checks the eight balanced orientation masks on four vertices, the normalized four-vertex tournament split and its matrix products, and the five-vertex classification and minor sum over 64 normalized sign patterns. [Tests](test_square_tournament.py) independently compute the minors and check the Fourier modes numerically. The operator and Fourier arguments are written mathematics.
