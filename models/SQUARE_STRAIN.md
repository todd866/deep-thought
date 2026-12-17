# Dimension as the tolerance shrinks

Fix $n≥3$ labels in the [vector model](SQUARE_MATCHING.md), a common cone of half-angle $\arcsin ρ$ with $0<ρ≤1/8$, and signal $S=ρ/288$. For every chosen pair separately, a single baseline must admit an alternative in the same cone changing that pair's payoff by at least $S$ and every other payoff by at most $τS$. Write $D$ for the minimum ambient dimension.

For $0<τ≤1/16$ we obtain
$$\max\{(\log n)/6,\min(n/16,1/(5400τ))\}≤D≤\min\{n-1,O(\log n/τ)\}.$$
More precisely, the [packing proof](SQUARE_PACKING.md#holding-the-signal-and-cone-fixed) gives $D≥\log n/\log(1+128·18\sqrt2/27)$. For each **fixed** $α>0$,
$$τ=n^{-α}\quad\Longrightarrow\quad D=Θ_α(n^{\min(α,1)}).$$
The constants are uniform in cone size. At fixed positive tolerance the order is logarithmic, while at zero tolerance it is exactly $n-1$. The bounds here need not match for other varying tolerances.

## Lower bound from a null vector

Let $G$ be the baseline Gram matrix. In this cone all dots are at least $1-2ρ^2$, and the corresponding sines lie in $[0,2ρ]$. As a function of the sine, the score has slope between $1/24$ and $1/16$. For the change $E$ in the Gram matrix, the signal entry has magnitude at least $A=(16S)^2/2=ρ^2/648$. Indeed the absolute difference of squared sines is at least the square of their difference, and the sum of cosines is at most two. Every other entry has magnitude at most $4ρ·24τS=216τA$ by the same identity with cosine sum at least one. The diagonal is fixed.

Suppose $D≤n/16$. Project orthogonally onto the row space of $G$ by $P$. Its diagonal sums to at most $D$, so two distinct indices $i,j$ have diagonal at most $2D/n$. Choose the alternative for this pair. Take $v=e_i±e_j$ with the sign making $v_i v_j E_{ij}<0$, and $z=v-Pv$. Then $Gz=0$. Each of the two selected coordinates of $Pv$ has magnitude at most $4D/n≤1/4$ since $|P_{ij}|≤\sqrt{P_{ii}P_{jj}}$. Also $‖Pv‖_2≤2\sqrt{2D/n}$, so $‖z‖_1≤2+2\sqrt{2D}≤5\sqrt D$.

The target contributes at most $-2(3/4)^2 A≤-A$ to $z^TEz$. The remaining entries contribute at most $216τA‖z‖_1^2$. Since $G+E$ is positive semidefinite this forces $1≤5400τD$. The alternative need not have a small rank for this argument.

## Changing a pair while protecting both incident rows

Start with unit code vectors of pairwise absolute dot at most $μ≤1/32$, and lift each $u$ to $(\sqrt{1-ρ^2},ρu)$ as in the packing proof. In the transverse coordinates write the selected pair as $u,v=zu+\sqrt{1-z^2}w$ with $u,w$ orthonormal. Replace $z$ by $z'$ half a unit toward the opposite sign, subtracting $1/2$ when $z≥0$ and adding it otherwise. Thus $|z'|≤1/2$.

For each other vector with dots $a,b$ against the original pair, use coordinates
$$a u + y(t)w + r(t)h,\qquad y(t)=\frac{b-at}{\sqrt{1-t^2}},\quad r(t)=\sqrt{1-a^2-y(t)^2}.$$
Keep its unit residual direction $h$ fixed as $t$ changes from $z$ to $z'$. Both incident dots remain exactly $a,b$. The old squared second coordinate is at most $2μ^2$, the new one at most $3μ^2$. Both residual lengths exceed $1/2$, and their difference is at most $3μ^2$ by rationalizing. For two unselected vectors the second-coordinate products therefore change by at most $5μ^2$, and the residual product by at most $6μ^2$. Their transverse dot moves by at most $11μ^2$.

At transverse dot $t$ the lifted sine is $s(t)=ρ\sqrt{(1-t)(2-ρ^2(1-t))}$. For $|t|≤1/2$ it is at most $2ρ$. Subtracting squares on the target gives
$$|s(z)-s(z')|=\frac{ρ^2|z-z'|(2-ρ^2(2-z-z'))}{s(z)+s(z')}≥ρ/8.$$
The payoff change is at least $ρ/192>S$. The other transverse dots remain within $1/16$ of zero since $μ+11μ^2≤1/16$. On that interval $s(t)≥ρ$, so subtracting squares bounds sine change by $ρ$ times dot change. Their payoffs move by at most $11ρμ^2/16$. Choosing $μ^2≤τ/216$ suffices.

## Two code families

The [binary construction](SQUARE_PACKING.md) with $m≥2\log(8n)/μ^2$ transverse coordinates gives the stated general upper bound. The [exact construction](SQUARE_RESIDUAL.md) at scale $ρ/3$ supplies the cap $n-1$.

For $0<α<1$, choose a fixed integer $k≥2/α$. Take the smallest power of two $q≥k/μ$, with $μ=\min(1/32,\sqrt{τ/216})$. A field of size $q$ can be obtained from the roots of $X^q-X$ in a splitting field over the binary field. Its derivative is $-1$, and the roots are closed under addition, multiplication and inversion of nonzero elements by the power-of-two identity. Each polynomial of degree at most $k$ gives a normalized indicator vector of its graph in $q^2$ coordinates. Two distinct graphs share at most $k$ points by the polynomial root bound. Thus coherence is at most $k/q≤μ$. There are $q^{k+1}≥n$ choices, and $1+q^2=O_α(n^α)$. For $α≥1$ the exact construction already matches the lower order.

[Lean](SquareStrain.lean) checks the scalar residual and obstruction estimates. The projection and code arguments are written proofs. The [calculator](square_strain.py) implements the dot update and prime-field graph codes. The [tests](test_square_strain.py) exercise all 729 six-dot patterns from the binary example and count roots for every monic quadratic modulo 67. These checks do not constitute a noise model for physical measurements.

The [dual rank bound](SQUARE_DUAL_RANK.md) strengthens the lower estimate when relative tolerance decreases slowly, including inverse-logarithmic precision.
