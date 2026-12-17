# When the game selects uniform spacing

Assume all cue frames in the [complete game](SQUARE_CLIQUE.md) share one plane. Every vertex has a center **line** of angle $θ$ modulo $π$. For any finite size with uniform distinct pairs, the unique optimal configuration up to rotation and relabeling is equally spaced. With independently drawn phases the unique optimal distribution is uniform. The two sampling rules have different finite scores.

## Pair payoff

At separation $t$ reduced to $[0,π]$ the best win probability is
$$
f(t)=\frac12+\frac{\sqrt2}{8}(1+\cos((t-π/2)/2)).
$$
Indeed both absolute rounded cross terms equal $\sin t$ in the common plane. The [edge estimate](SQUARE_SWAP.md#an-edge-estimate) gives the bound. The [polygon leaf construction](SQUARE_CLIQUE.md#realization-and-calibration) attains it for every pair simultaneously, since a cue fixes the center and leaves may be chosen individually. This works even at coincident lines of distinct vertices.

## Distinct vertices

List the $n$ centers cyclically with repeats allowed. Let $d_{ij}$ be the forward arc to the center $j$ places beyond $i$, using the ordered gaps summing to $π$. For fixed $1≤j<n$ these arcs average $jπ/n$. Since $f''≤-1/32$ on the interval, Jensen's inequality gives
$$
\frac1{n-1}\sum_{j=1}^{n-1} f(jπ/n)-p_{\rm win}
≥ \frac1{64 n(n-1)}\sum_{i,j}(d_{ij}-jπ/n)^2 .
$$
This proves optimality, and the $j=1$ term forces equal spacing at equality. It also bounds the root mean square arc error by eight times the square root of the score deficit, in radians. The left score uses different vertices even when some of their angles agree.

## Independent phases and the infinite limit

Draw two independent uniform labels in a continuous interval, so they are distinct almost surely. A fixed measurable map assigns each label a line with distribution $μ$. The players know this map and still receive labels as in the finite game. Thus equal phases of distinct labels cause no ambiguity. Conditional on any shared randomness, the best score is the double integral of $f$ against $μ$ twice.

Put $m_k=\int e^{2ikθ}dμ(θ)$. Then
$$
p_∞-p_{\rm best}(μ)=\frac1π\sum_{k=1}^{∞}\frac{|m_k|^2}{16k^2-1},
\qquad p_∞=\frac12+\frac{\sqrt2}{8}+\frac1{2π}≈0.83593164.
$$

To verify it, integrate $\cos(t/2-π/4)\cos(2kt)$ on $[0,π]$. The result is $2\sqrt2/(1-16k^2)$ including $k=0$, and the sine terms vanish by symmetry. The coefficients are absolutely summable, so the series of the continuous periodic payoff can be integrated termwise. Independence turns each cosine into $|m_k|^2$. All nonconstant moments must vanish at equality, which characterizes uniform measure by density of trigonometric polynomials. After $K$ terms the omitted loss is at most $1/(15πK)$ by comparison with the inverse-square tail.

With density $(1+ρ\cos(2kθ))/π$, $|ρ|≤1$, the loss is exactly $ρ^2/(4π(16k^2-1))$. Concentration in the first harmonic costs more than the same amplitude at high frequency. A common phase shift is invisible.

For equal mass on $n$ equally spaced lines, the only nonzero moments are multiples of $n$. The independent score lies below $p_∞$ by order $n^{-2}$. To convert it to distinct sampling subtract the diagonal contribution $f(0)/n$ and divide by $1-1/n$. This explains why the finite complete graph can exceed the continuum limit. The distinct optimum converges by Riemann sums.

The [calculator](square_harmonics.py) and [tests](test_square_harmonics.py) compare direct pair averages with the spectral sum, including unequal masses and single-harmonic perturbations. The tail estimate is analytic, with floating-point evaluation. This is an optimization over phase assignments. It provides no dynamical law driving oscillators to those assignments. Unrestricted cue-dependent planes are covered separately for [up to six vertices](SQUARE_HEXAGON.md).

[Payoff-driven dynamics](SQUARE_SPLAY.md) give a sufficient update law for equal spacing, a frequency threshold for locking and an explicit reversible extension.
