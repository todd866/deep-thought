# When extra oscillators help players change strategy

Use the [same winding change](SQUARE_SWEEP.md) from two to zero, with one active phase and $m\ge1$ independent uniform spectator phases. Alice can send one bit per round. This changes the rules of [Google's benchmark](SQUARE.md). The cost here is the maximum over transition stages of the mean probability of losing. Duration is unrestricted.

Bound each row's sending probability by a Lipschitz constant $L\ge24$ for the $\ell_r$ norm of the vector of shortest circular distances, $1\le r\le\infty$. Keep joint continuity and equal phase-averaged sending probabilities across rows. Write $K=m^{\max(0,1/r-1/2)}$. For the infimum peak cost $P$,

$$
\frac{1}{144L(1+LK/\sqrt3)}\le P\le\frac{64}{27KL^2}.
$$

With a separate slope allowance for each phase ($r=1$), the optimal cost falls in proportion to $1/\sqrt m$ up to constant factors. With a Euclidean budget or maximum distance ($r\ge2$), the cost stays bounded away from zero at fixed $L$. The difference comes from how much simultaneous changes can affect the message.

## Lower bound

Use the [half-weight stage](SQUARE_SWEEP.md) and its good sets of masses $A,C$, separated by $g=1/(2L)$ in spectator distance. Their complement has mass $B$ and costs at least $B/(72L)$. The argument there for separation uses only the Lipschitz bound between the two slices, so applies in this metric too. We have $2AC\ge1/2-B$. If either good set is empty then $B\ge1/2$.

Otherwise take distance to the first set, rescale $[\delta,g-\delta]$ to $[0,1]$ and clamp, with $0<2\delta<g$. Smooth by periodic convolution with a smooth probability kernel supported within radius $\delta/2$. The result $f$ stays constant zero and one near the respective good sets. Its gradient vanishes there and has dual norm $\|\nabla f\|_q\le1/(g-2\delta)$ everywhere, by averaging the Lipschitz inequalities and taking directional derivatives. Here $1/q+1/r=1$.

Let $Y$ be uniform and $V$ independent uniform on the unit cube centred at zero. On the torus $Y+V$ is independent of $Y$, and at fixed $t$, $Y+tV$ is independent of $V$. Each velocity coordinate has variance $1/12$. Thus for any fixed vector $u$, $E|u\cdot V|\le\|u\|_2/\sqrt{12}\le K\|u\|_q/\sqrt{12}$. Integrating along the path gives

$$
2AC\le E|f(Y+V)-f(Y)|
\le\int_0^1 E|\nabla f(Y+tV)\cdot V|\,dt
\le\frac{BK}{\sqrt{12}(g-2\delta)}.
$$

Send $\delta$ to zero and combine with $1/2-B\le2AC$ to obtain the lower bound.

## Construction

For $1\le r\le2$ use $Z=m^{-1/q}\sum_j d(y_j,0)$, which is 1-Lipschitz by Hölder. In the earlier construction use mixing fraction $t$ equal to $b(s-Z)$ clamped to $[0,1]$, sweeping $s$ from zero to $\max Z+1/b$. Set $a=b=L/2$. The active and spectator contributions to the slope sum to at most $L$. Averaging over the active phase still gives one half for every row, conditional on the spectators.

Each distance is uniform on $[0,1/2]$, hence distributed as a fair bit divided by four plus an independent uniform residual on $[0,1/4]$. Condition on all residuals except one. Different bit totals give adjacent intervals with disjoint interiors. The unscaled sum has density at most $4\binom m{\lfloor m/2\rfloor}2^{-m}\le4/\sqrt{m+1}$. For the last step the central probability from $2k$ to $2k+1$ is multiplied by $(2k+1)/(2k+2)$ and then stays unchanged at $2k+2$. Induct from zero using $(2k+1)(2k+3)\le(2k+2)^2$.

Thus the density of $Z$ is at most $4/K$. The slice loss integrates to $4/(27a)$ over the mixing fraction and vanishes at both endpoints. Changing variables gives the claimed upper bound. For $r\ge2$ use one spectator alone, giving $32/(27L^2)$.

## Countably many phases

Require product continuity and impose the same bound for finite coordinate changes. For $r\ge2$ the lower bound persists with $K=1$. Indeed truncating changes and taking limits gives the bound for finite norm displacements. For any $0<\eta<g$, projections of the two compact good sets onto sufficiently many initial coordinates have separation at least $g-\eta$. Otherwise nested nonempty compact sets of pairs at projected distance at most $g-\eta$ would yield a pair violating full separation. Apply the smoothed separator on this finite projection. Its lifted gradient is supported inside the original bad set. Let $\eta$ go to zero.

For $r<2$ the infimum is zero by finite constructions. No continuous rule attains zero. A change of winding forces a zero-range point on a circle, and at that stage continuity gives a positive-loss open neighbourhood of positive product measure.

## Exact examples

For $r=1$, $L=48$, the construction gives the following rounded peak probabilities.

| Spectators | 1 | 2 | 4 | 8 | 16 | 64 |
|---|---:|---:|---:|---:|---:|---:|
| Peak loss | 0.00051440 | 0.00050704 | 0.00034278 | 0.00024653 | 0.00017603 | 0.00008865 |

The peak occurs at $s=m/4+1/(2b)$. The uniform densities and the loss profile are symmetric and decrease away from their centres. Convolution preserves this property by expressing each profile as a mixture of centred interval indicators and measuring overlap. [Exact integration](square_metric.py) uses the CDF $2^m\sum_{j=0}^m(-1)^j\binom mj(z-j/2)_+^m/m!$ from inclusion-exclusion on a simplex. It integrates each density term against the two quadratic halves of the loss. [Tests](test_square_metric.py) compare one and two spectators against independent quadratures. The general bounds are written proofs.
