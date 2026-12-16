# Waiting trades time for one fewer phase reading

Keep the [linear reference model](PHASE_DRIFT.md). The width is $k\ge3$, phases are turns, the initial state is uniform, and the observer sees $y_t=x_t+A+tB$. Both reference parameters are independent uniform turns drawn once per run. Direction is chosen fairly. The sensor has no side information about the random parameters.

| Readings | Earliest last tick, counting from zero | Exact phases | Specified cosine signs |
|---|---:|---:|---:|
| At most three | No finite schedule | 50% | 50% |
| Four | $2k+2$ | 100% almost surely | 58.333% |
| Five | $k+2$ | 100% almost surely | 55.208% |

Accuracy is the probability of guessing the direction correctly. Exact phases allow exact equality tests. The signs column uses harmonics chosen from the relation. It does not optimize over all binary sensors. Each row concerns a single run with no intervening feedback to the dynamics.

## The four readings

Read ticks $0,k,2k+1,2k+2$. Subtract the three-term residual at tick zero from the same residual at tick $k+1$. Both are $(1-k)B$, so the shared reading at $k+1$ cancels and

$$-y_0+2y_k-2y_{2k+1}+y_{2k+2}=0\pmod1.$$

The reverse law on these four phases is independent uniform, as shown below. The forward law is uniform on the single constraint. Thus the exact test identifies direction almost surely.

For one sign per reading use the cosines at harmonics $1,2,2,1$ and guess forward on positive product. After multiplying by signed coefficients the forward turns are uniform subject to zero sum. The product mean is the integral of the square of the [half-circle correlation](PHASE_DIRECTION.md), namely $\int_0^1(1-4\,\mathrm{dist}(u,\mathbb Z))^2\,du=1/3$. All smaller sign moments vanish. The reverse product is fair. Accuracy is $1/2+1/12=7/12$. Independent flips with probability $p\le1/2$ reduce the advantage to $(1-2p)^4/12$.

## Why three never work

A list of measured turns is an integer linear image of the uniform initial phases and the two reference parameters, plus a translation. Full row rank gives independent uniform output because the torus map is onto. For linear dependence, assign coefficients $c_t$ to the selected ticks and write $C(z)=\sum_t c_t z^t$.

The reference columns require $C(1)=C'(1)=0$. The recurrence columns require divisibility by $P(z)=z^k-\sum_{j<k}z^j$. Indeed the coefficient row for tick $t$ is the remainder of $z^t$ modulo $P$, in the basis of the first $k$ powers. The offset only translates the image. A positive real root $\lambda$ of $P$ lies between 1 and 2 by the signs at those endpoints. Every dependence therefore annihilates $1,t,\lambda^t$. Their evaluation matrix on any three distinct ticks is nonsingular by strict convexity. This also holds on reflected ticks, so every triple in either direction is independent uniform. Adaptive selection of distinct integer ticks cannot help with three samples, since the probability of each schedule and decision can be computed by restricting its fixed-schedule law to the histories that select it.

On the four proposed ticks the three columns leave at most one independent relation. The displayed relation has polynomial

$$E(z)=(z^{k+1}-1)L(z),\qquad L(z)=(z-1)P(z)=1-2z^k+z^{k+1}.$$

Its coefficient at the last tick is one. The preceding three readings are uniform, so the constraint gives the entire law. For the reverse run, test the reflected ticks $0,1,k+2,2k+2$ in a forward run. Any relation has the form $C=LM$ with $\deg M\le k+1$ because both $P$ and $z-1$ divide $C$. Write $m_i$ for the coefficients of $M$. The absent ticks $k-1$ and $k$ give $m_{k-1}=0$ and $m_k=2m_0$. The absent tick $2k$ gives $m_{k-1}-2m_k=0$, forcing $m_0=0$. This leaves only three ticks, already proved independent. Hence the reverse law has full rank.

## Why a shorter four-reading schedule fails

Translate the first tick to zero. The time shift preserves uniform initialization and the affine reference law. Since $P(1)\ne0$, every nonzero relation is $C=L M$ with $M(1)=0$. Suppose its span is at most $2k+1$, so $\deg M\le k$. Write $s$ for the number of terms of $M$, and $t$ for that of $(z-2)M$. Then $s\ge2$ and $t\ge3$, since a binomial cannot vanish at both 1 and 2.

For degree below $k$ the two pieces $M$ and $z^k(z-2)M$ have disjoint supports, giving at least five terms. At degree $k$ they overlap only at $k$. Without cancellation, four terms would require $s=2,t=3$. But $M$ would be proportional to $1-z^k$, giving $t=4$. With complete cancellation the leading coefficient equals twice the constant. Then $s\ge3$, and four terms require $s=t=3$. Up to scaling $M=1-3z^j+2z^k$ with $0<j<k$. In $(z-2)M$ every overlap adds same-sign contributions, giving at least four terms. This rules out the shorter span in either direction.

## A finite phase alphabet changes the result

Take the dynamics, initialization, offset and reference themselves in $\mathbb Z/q$, with $q\ge2$. At ticks $0,k,k+1$ write the observed triple as $(U,V,W)$. Put $g=\gcd(q,k-1)$ and $h=\gcd(g,2)$. Forward, $U,V$ are independent uniform even conditional on $B$, and $U+W-2V=(1-k)B$. Thus the law is uniform on the triples with $U+W-2V$ divisible by $g$.

In reverse the underlying triple is $(2x_k-x_0,x_1,x_0)$. Here $x_0,x_1,x_k$ are independent uniform because $k\ge3$. Conditional on $A,B,x_k$, the first two observed entries are independent uniform and $U+W=2(x_k+A)+(k+1)B$. This last sum is uniform on multiples of $h$. The forward support is contained in the reverse support, giving optimal accuracy $1-h/(2g)$.

For $k=4,q=3$ this is $5/6$. Rounding each continuous reading independently to one of three bins still gives 1/2 because the two continuous triple laws coincide. Thus changing the state space before evolution and changing the precision of the final readout can give different experimental predictions.

[Search](phase_sparse.py) · [Tests](test_phase_sparse.py) · [Lean identities](PhaseSparse.lean). The search eliminates the reference columns directly. The rank and timing arguments are analytical. Lean checks cancellation of the four-reading residual and when the earlier three-term residual vanishes.

[Crossing the two reference laws](PHASE_REFERENCE.md) shows that the 5/6 versus 1/2 comparison also changes the slope distribution. An unobserved mixture of slopes can exactly mimic the three-state model. A randomized final sensor gives a separate test.
