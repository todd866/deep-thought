# A long apparent lock need not be an attractor

In the [additive torus register](PHASE_CLOSURE.md), exact locking permits a finite code. Under independent uniform initialization almost every trajectory exhibits arbitrarily long intervals of approximate locking. Almost none settle there. The distinction is between a preselected start, a retrospective search and an infinite tail.

All errors here are exact weighted phase sums in turns, observed before ternary rounding. Nothing here gives the probability of a run of rounded matches.

## A register carries its own error dynamics

Let $k\ge2$ and $m=k-1$. The phase recurrence is $x_{i+k}=d+\sum_{j<k}x_{i+j}$ modulo one. Define $D_i=m(x_{i+k}-x_i)$ modulo one. The constant offsets cancel on subtraction, so the $D_i$ obey the original recurrence with offset zero. The map from the initial phase register to its first $k$ errors is a translated torus covering of degree $m^{k+1}$ by the [finite kernel argument](PHASE_CLOSURE.md). It carries a uniform start to a uniform error register. Shifting either register is invertible and preserves that measure.

This gives a precise sense in which different underlying states are indistinguishable. Every initial error word has $m^{k+1}$ lifts. Reading subsequent errors never separates these lifts because they all follow the same error recurrence.

## What small errors imply if they persist

Take centered representatives $u_i$ of $D_i$. If $|u_i|\le B<1/4$ throughout a run, the integers

$$s_i=u_{i+k}-\sum_{j<k}u_{i+j}$$

are constant wherever defined within it. The difference between neighbors is $u_{i+k+1}-2u_{i+k}+u_i$, strictly smaller than one in absolute value. Call the common integer $s$.

On an infinite such tail the auxiliary quantity $E_i=\sum_{j<k}u_{i+j}^2-u_{i+k}^2$ satisfies

$$E_i-E_{i+1}=2(u_{i+k+1}-u_{i+k})^2.$$

This identity uses $u_i+u_{i+k+1}=2u_{i+k}$. The quantity is bounded below by $-B^2$. Hence increments tend to zero. Every fixed finite lag then has vanishing difference and $s-(1-k)u_i$ tends to zero. Thus $u_i\to -s/(k-1)$. In particular if $(k-1)B<1$ the limit is zero. The auxiliary quantity is a proof device on a lifted trace, with no identification as physical energy.

At width four any persistent bound strictly below a quarter turn forces convergence to zero. Both qualifications matter across widths. Width three admits the repeating word $(1,-1,-1,-1)/4$ at the boundary. Width six admits a constant error of $1/5$, with $s=-1$.

## How rare is a preselected run?

Let $a_0=1$ and $a_j$ be the sum of the preceding $k$ terms, with negative indices zero. For a fixed start and $n\ge0$,

$$\Pr\bigl(|u_i|\le B\ \text{for }0\le i< k+n\bigr)\ \le\ (2B)^k/a_n,\qquad 0\le B<1/4.$$

Fix the first $k-1$ errors. Any two surviving choices of the remaining coordinate have the same initial integer $s$ if $n\ge1$. Indeed the difference of those integers involves only the last initial coordinate and the first new one, so its absolute value is at most $4B<1$. By branch constancy, subtraction now gives a homogeneous real recurrence for the difference. An initial separation $\delta$ becomes $a_n\delta$ at the final tick. Both final entries lie in the tolerance interval. The surviving slice has diameter at most $2B/a_n$ even if disconnected. Integrating over the first $k-1$ entries proves the bound. For $n=0$ uniform initialization gives equality directly.

At width four and $B=1/8$, twenty consecutive readings have $a_{16}=20569$, so the upper probability is $1/5265664$. Searching 1,000 prescribed starting positions multiplies the upper bound by 1,000, without requiring independent windows. Include every eligible start when selecting the best-looking interval. The bound concerns the specified uniform null and needs modification for measurement errors or biased initialization.

The impulse at least doubles every two steps since it is nondecreasing and $k\ge2$. Thus infinite survival from a fixed start has probability zero. A countable union over start times proves that eventual convergence to zero has probability zero. In particular the locked set has no open attracting basin.

## Why a long enough search still succeeds

The zero-offset error update is the integer companion matrix $A$ of $P(z)=z^k-\sum_{j<k}z^j$. It has no unit-modulus eigenvalues. Indeed $(z-1)P(z)=1-z^k(2-z)$ would require $|2-z|=1$ on the unit circle, forcing $z=1$, while $P(1)=1-k$.

For every nonzero integer frequency $v$, the frequencies $(A^T)^jv$ are all distinct. Repetition would give an eigenvalue of a positive power equal to one. Under uniform initial error, the associated unit complex exponentials are orthogonal. The squared mean norm of their time average over $N$ steps is $1/N$. On the subsequence $N=l^2$, the expectations are summable, so the squared averages sum to a finite value almost surely. Bounded summands fill the gaps between consecutive squares. Taking the countable intersection over frequencies and uniformly approximating continuous functions by trigonometric polynomials gives uniform spatial averages for almost every orbit.

For every finite run length and positive tolerance there is an open neighborhood of the zero error register giving that run by continuity. A continuous nonnegative function supported there with positive integral has positive time average. Thus almost every trajectory visits such a neighborhood infinitely often. Taking countably many lengths and tolerances tending to zero gives arbitrarily long, arbitrarily close apparent locks along the same trajectory.

## Approaching without reaching

At width four, $P$ has a real root $\theta$ strictly between $-1$ and zero and another $\lambda$ between one and two, by signs at the endpoints. For any exactly locked trajectory, adding $c\theta^i$ to each turn gives a new valid trajectory. Its error is $3c(\theta^4-1)\theta^i$ modulo one. For sufficiently small nonzero $c$ it approaches zero and never reaches it. By contrast the perturbation $c\lambda^i$ escapes any fixed tolerance below a quarter turn, starting arbitrarily close. At the first crossing its absolute lifted error is less than twice the tolerance, so there is no wrap to hide the exit. This is local instability despite the existence of converging trajectories.

[PhaseBasin](PhaseBasin.lean) verifies the identity, finite sum bound and decay of increments. [PhasePlateau](PhasePlateau.lean) checks constancy of the integer branch and the limit for bounded lifts. [PhaseSurvival](PhaseSurvival.lean) checks the finite-run slice argument through the bound on final separation. [Calculator](phase_survival.py) and [tests](test_phase_survival.py) use rational arithmetic. The measure, covering and recurrence-frequency arguments here are analytical.

[Active capture](PHASE_CHOICE.md) adds an incoming pulse and an exact error sensor. Capture becomes possible, but selecting the intended alphabet requires extra information and uniform capture cannot be continuous at a fixed deadline.

[PhaseThreshold](PhaseThreshold.lean) proves convergence to zero when the lifted error stays within a bound B satisfying both 4B < 1 and (k−1)B < 1 at width k ≥ 2. The second condition follows from the first at width four.
