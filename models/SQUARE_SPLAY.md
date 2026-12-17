# A locking law with reversible hidden coordinates

Take the [common-plane payoff](SQUARE_HARMONICS.md) as an interaction potential. This is a modeling choice. The game defines a score and supplies no equation of motion. We choose gradient ascent with constant frequency offsets, equal population weights and step length 16. Under these assumptions the following statements hold.

* Equal frequencies converge to equally spaced line phases from every distinct start. Centered errors at least halve each step.
* Unequal frequencies admit a collision-free lock in some cyclic order exactly when every successive gap in the sorted frequencies is strictly less than $1/(8n)$.
* In the continuum a frequency profile can force an entire interval of ranks to share one phase. The same update has an invertible extension and an exactly time-reversible doubled system. Observing the locked phases alone does not determine hidden evolution.

## Fixed order and the jump at contact

Use unwrapped angles $x_0≤⋯≤x_{n-1}≤x_0+π$, with the cyclic gap included. Work in the frame moving at mean frequency. Put
$$
h(t)=f'(t)=-\frac{\sqrt2}{16}\sin((t-π/2)/2),\quad 0≤t≤π,
\qquad 1/32≤-h'(t)≤\sqrt2/32<3/64.
$$
For each $j<i$ add $h(x_i-x_j)/n$ to the velocity of $i$ and subtract it from that of $j$. Write the resulting interaction as $F(x)$. Update by
$$
T(x)=x+16(ω-\bar ω+F(x)).
$$
At equality of phases the stored rank breaks ties. This convention matters because $h(0)-h(π)=1/8$. The interaction is the gradient of the sum of unordered pair scores divided by $n$. With constant offsets the linear term $\sum(ω_i-\bar ω)x_i$ tilts that potential.

For any adjacent gap $g=x_{i+1}-x_i$, taking $x_n=x_0+π$ and $ω_n=ω_0$,
$$
g'=g+16(j-cg),\qquad j=1/(8n)+ω_{i+1}-ω_i,\qquad 1/32≤c≤\sqrt2/32.
$$
Indeed the mutual pair contributes $2h(g)=1/8-2c_0g$ before division by $n$. Every other vertex contributes a difference of forces across the same gap, hence $-c_k g$. Average the slopes with multiplicities. Cyclic relabeling works since $h(π-t)=-h(t)$.

## The unique lock in each admissible order

Extend $h$ linearly beyond both endpoints using their endpoint derivatives. This auxiliary continuation keeps the same slope bounds on all real inputs. A difference $F(x)-F(y)$ equals minus a symmetric weighted graph Laplacian applied to $x-y$, with the negative secant slopes divided by $n$ as edge weights. On the mean-zero subspace its positive Laplacian has spectrum in $[1/32,\sqrt2/32]$ because $\sum_{i<j}(v_i-v_j)^2/n=\sum_i v_i^2$ there. Hence at fixed mean
$$
(1-\sqrt2/2)‖x-y‖≤‖T(x)-T(y)‖≤\tfrac12‖x-y‖ .
$$
The continued map has a unique fixed point at that mean. If all $j≥0$, the closed ordered chamber is forward invariant and strictly positive gaps stay positive at every finite step. The limiting gaps satisfy $g=j/c$. Thus strict positivity of every source is necessary and sufficient for a distinct stationary lock. Any negative source eventually forces exit from the order, by iterating $g'≤g/2+16j$ while inside. No rule for reordering after exit is assumed. Equal spacing is stationary for equal frequencies by cancellation of opposite arcs, proving convergence. The payoff then increases strictly away from the lock since the Hessian norm is at most $\sqrt2/32$ and the step is less than twice its reciprocal.

If a successive gap in the sorted frequency list reaches $1/(8n)$, every cyclic order crosses that cut downwards somewhere, violating strict positivity. Otherwise descending order works, including the upward wrap. This is an existence test. It does not say that an arbitrary initial order sorts itself. In particular the threshold uses the largest neighboring frequency gap and can allow total spread nearly $(n-1)/(8n)$ when intermediate frequencies fill the interval.

## Continuum and the creation of a phase atom

Use a right-continuous nondecreasing lift $X(u+1)=X(u)+π$ and a bounded right-continuous periodic offset $ω(u)$. On $0≤u<1$ replace the pair sum by
$$
F(X)(u)=\int_0^u h(X(u)-X(s))\,ds-\int_u^1 h(X(s)-X(u))\,ds .
$$
The same contraction proof works in mean-zero $L^2[0,1]$. The symmetric kernel is bounded, and half the double integral of squared differences equals the centered squared norm. Monotone lifts of span at most $π$ and fixed mean form a closed subset up to null sets, as seen by passing to an almost-everywhere convergent subsequence and taking monotone representatives.

For $u<v<u+1$ the gap formula now has $j=(v-u)/8+ω(v)-ω(u)$. For intermediate ranks $s$ the two positive force terms sum to $1/8$ minus a slope times $X(v)-X(u)$, since their arguments add to that gap. Outside the interval use the secant estimate. The identity holds across the seam by cyclic relabeling. Thus if $u/8+ω(u)$ is nondecreasing on the lifted line, the chamber is invariant. At the fixed point the same equality holds pointwise for right-continuous representatives, so
$$
(32/\sqrt2)j ≤ X(v)-X(u) ≤ 32j .
$$

In particular an interval of ranks collapses to one phase exactly when the lifted source is constant there. For $ω(u)=-a u/8$ on $[0,1)$ repeated periodically, $0≤a<1$ gives a strictly increasing profile with an empty arc at the seam for $a>0$. At $a=1$ the entire population tends to one phase. A strictly decreasing lifted source anywhere rules out an ordered fixed point. This is a rank-dependent frequency assignment. Relabeling the offsets can change the conclusion.

## What is reversible?

On the continued space, given $y$ solve $x=y-16(ω-\bar ω+F(x))$ by contraction with constant at most $\sqrt2/2$. Thus the update is bijective there. The ordered chamber need not be onto itself. Repeated reversal can magnify small errors exponentially. The linear continuation after an order crossing is a mathematical extension of the chosen rank law.

On two copies use $G(x,z)=(T(x),T^{-1}(z))$. Swapping the copies is an involution $R$ satisfying $RGR=G^{-1}$. With $x$ at its lock, the observed first coordinate stays fixed while an off-lock hidden coordinate moves. This example requires a hidden expanding direction and allows unbounded continued coordinates. It gives no thermodynamic cost or physical evidence for an upstream time variable. In finite dimensions a bounded invariant region of positive finite volume could not support volume-preserving dynamics concentrating almost every first coordinate at a single point, by invariance of the projected distribution.

[Lean](SquareSplay.lean) checks six scalar steps including gap preservation and the obstructing frequency cut. The force reduction, contraction and continuum arguments are written mathematics. The [calculator](square_splay.py) works in a fixed order, compares exact supplied frequency values for the threshold and uses floating point for trajectories. [Tests](test_square_splay.py) cover small frequency lists, payoff ascent, the threshold profile and reversal on the continued space.

## A finite population approximates the continuum lock

For the linear profile above, sample $n$ midpoint frequencies and embed the discrete fixed point as a step function with those same rank cells. Match the lifted means. Its root mean square distance to the continuum fixed point is at most $4(1-a)/(\sqrt{12}n)$.

Indeed, at rank $u$ in a cell with midpoint $q$, the force from other cells is exactly the discrete sum. Within its own cell the step function feels $(u-q)/8$ from the rank convention, while the frequency difference is $-a(u-q)/8$. The residual velocity therefore has norm $(1-a)/(8\sqrt{12}n)$. Multiply by the step length 16 and divide by one minus the contraction factor. For a nested finite refinement the same argument uses the finer cell midpoints, whose mean squared deviation within each coarse cell is no larger. The approximation becomes exact at the collapsed profile.

A [bounded reversible extension](SQUARE_BATH.md) replaces the expanding hidden copy by a square-summable line of cells. A finite ring predicts a visible return.
