# Bounded reversible motion behind a locked phase

The [doubled phase system](SQUARE_SPLAY.md) allowed an unbounded hidden coordinate. Here is a bounded alternative. It extends the [linear scatterer](SCATTER.md) to a nonlinear phase response. **For every finite total squared amplitude, the visible deviations tend to zero in both time directions.** The complete update is invertible, time reversible and preserves the total squared amplitude. A finite ring instead gives a measurable return after a prescribed delay.

## A local gate

Take a real Hilbert space $H$ and a continuous $A:H→H$ with $‖A(x)‖≤‖x‖/2$. In the phase example use the mean-zero space, fix the lock $q$, and set $A(x)=T(q+x)-q$ using the continued rank update. The contraction estimate gives the hypothesis, including for continuum profiles. This construction describes deviations in a rotating frame.

For a pair $(x,y)$ with radius $r=\sqrt{‖x‖^2+‖y‖^2}>0$, write $u=x/r$ and $v=y/‖y‖$ when $y≠0$. At fixed $r,v$ set $a=A(rv)/r$ and move the first coordinate by
$$
B_a(u)=u+(1-‖u‖)a.
$$
Preserve the pair radius and the direction of the second coordinate. Explicitly $C(x,y)=r(B_a(u),\sqrt{1-‖B_a(u)‖^2}\,v)$. Fix $(x,0)$ pointwise.

This gives a homeomorphism. The open unit ball maps into itself. To invert at $z$ solve $u=z-(1-‖u‖)a$ by contraction on the whole space. A solution outside the unit ball would have $‖z‖≥‖u‖-(‖u‖-1)/2>1$. The estimates
$$
(1-‖u‖)/2≤1-‖B_a(u)‖≤3(1-‖u‖)/2
$$
give continuity at the boundary in both directions, uniformly in the missing direction. Radius preservation handles the origin. In the interior the contraction is uniform in its parameters.

Use $J=C\,\mathrm{swap}\,C^{-1}$. This involution preserves pair radius and
$$
J(x,0)=(A(x),\sqrt{‖x‖^2-‖A(x)‖^2}\,x/‖x‖)
$$
for nonzero $x$. Thus a quiet input exactly implements the nonlinear visible update.

## Finite amplitude, infinite line

Each tick the gate takes the visible coordinate and the first incoming cell. The second output becomes the newest outgoing cell, the incoming queue advances and older emissions move outward. Use two one-sided square-summable sequences of cells. Exchanging the queues reverses time since $J^2=I$. The sum of the squared norms over all cells and the visible coordinate is constant.

Write $(u,b)=C^{-1}(x,y)/r$. Then $‖b‖≤2‖y‖/r$ by the boundary estimate and $1-‖u‖^2≤2(1-‖u‖)$. After swapping, the visible output has norm at most $r(1+‖b‖)/2$. Consequently
$$
‖x_{t+1}‖≤‖x_t‖/2+3‖y_t‖/2.
$$
The incoming norms tend to zero, so the visible norm tends to zero by geometric summation. Reverse the queues to get the same statement in the past. More quantitatively the forward sequence of visible norms has square-sum norm at most $2‖x_0‖+3‖y_{\rm incoming}‖_{\ell^2}$ by summing the shifted geometric kernels. Every fixed finite window of cells tends to zero as well, since each emission is bounded by its input pair radius.

A nonzero orbit therefore has no norm-convergent subsequence as time tends to infinity. Coordinatewise its only possible limit is zero, which has the wrong norm. The bounded sphere here is noncompact. An invariant probability distribution on these finite-amplitude states must concentrate at zero: each bounded truncated coordinate norm has constant expectation and converges to zero. This is a direct limit on stationary interpretations. No volume preservation, thermal efficiency or arrow of time follows from the squared-amplitude identity.

## A finite ring predicts a return

Recycle the output after $N≥1$ ticks, starting with $N$ quiet cells and visible amplitude $s>0$. The first $N$ visible updates equal $A^t(x_0)$. At the next gate the input norm is at least $\sqrt3 s/2$ from the first emission, while the visible norm is at most $s/2$. Hence $‖x_N‖/r≤1/2$. The inverse chart gives $‖u‖-(1-‖u‖)/2≤1/2$, so $‖u‖≤2/3$ and $‖b‖≥\sqrt5/3$. The outgoing visible norm is at least $r(3‖b‖-1)/2>3r/5>s/2$. Without recycling it would be at most $s/4$. A threshold halfway up the initial amplitude distinguishes the predictions at tick $N+1$. This return bound is specific to this gate and initialization.

The [numerical gate](square_bath.py) uses the closed-form inverse obtained from $u=z-a+‖u‖a$. [Tests](test_square_bath.py) compare the quiet trajectory with the original phase update, check the first echo, and reverse a nonempty ring. They use floating point. The conserved quantity is a mathematical norm on deviations.

## What the record can rule out

Let $E$ be the conserved sum of squared norms and $X=\sum_{t∈ℤ}‖x_t‖^2$. Even though the visible signal fades in both directions,
$$
\frac{E}{8/(3-\sqrt2)^2-1}≤ X ≤9E.
$$

Indeed $\sum_{t∈ℤ}‖y_t‖^2=E$. For $t≥0$ the inputs are the initial incoming queue. For negative ticks sum the pair budget backwards: those input squares sum to the initial outgoing squares plus $‖x_0‖^2$, since $x_t$ tends to zero in the past. The upper estimate now follows by taking the two-sided sequence norm of the recurrence, which is finite by the forward and backward estimates.

For the other direction both visible norms bound the pre-swap coordinates:
$3r‖u‖≤r+2‖x_t‖$ and $3r‖b‖≤r+2‖x_{t+1}‖$.
Take the Euclidean norm of this pair and use $‖u‖^2+‖b‖^2=1$. Thus $(3-\sqrt2)r≤2\sqrt{‖x_t‖^2+‖x_{t+1}‖^2}$. Summing squared inequalities and using $\sum r_t^2=X+E$ gives the lower bound. In particular an exactly zero visible history in both directions forces the entire deviation state to be zero. The estimates alone do not establish unique reconstruction for arbitrary histories.

A threshold recorder gives a different answer. Start with zero visible and outgoing deviations. For any unit vector $v$ put $N$ copies of $v/\sqrt N$ on the incoming line, followed by zeros. The budget is exactly one. The past is visibly zero and the forward recurrence bounds the peak by $3/\sqrt N$. Every positive threshold therefore admits a whole unit sphere of distinct preparations with the same all-quiet record. The map from $v$ to the initial state is isometric. In an infinite-dimensional phase space these spheres include spheres of arbitrarily large finite dimension. A common recording threshold supplies no bound on the total budget without an independent bound on duration or concentration.

[Lean](SquareBath.lean) verifies the involution, quiet response and conserved pair budget given the chart hypotheses, plus the scalar input and echo estimates. The chart, [history reconstruction](SQUARE_DECODE.md) and [minimal measurement criterion](SQUARE_READOUT.md) are written mathematics.
