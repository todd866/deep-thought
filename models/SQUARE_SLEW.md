# Winding, continuity and leakage in the binary game

Keep the [smooth density distortion model](SQUARE_TRANSPORT.md) with $0<\epsilon<1$. Require each conditional probability $p_i(x)$ of sending one on row $i$ to be $L$-Lipschitz in phase $x$ measured in turns. The rate limit is on the probabilities, not on each sample of a randomized bit. Bob may switch response tables without a rate constraint.

For perfect play the probability triple has minimum zero and maximum one at every phase, by the [parity obstruction](SQUARE_TRANSPORT.md#lower-bound-for-arbitrary-response-rules) and continuity. This locus is a hexagon of six unit edges in the probability cube. Along each edge one probability changes while the others stay at zero and one. Conversely any point on the hexagon permits perfect play by targeting a row on which the observed message is impossible.

Let $w\ne0$ be the integer winding of the triple around the hexagon. Orient it by the vertex order 001, 101, 100, 110, 010, 011. Write $\alpha=6|w|/L$. If $\alpha>1$ the requested winding is impossible. Otherwise, among perfect protocols with nominal message privacy, the smallest worst-case difference in message probability between two rows is

$$\epsilon\begin{cases}
1/2+\alpha/4 & 0<\alpha\le1/2,\\
2/3-(1-\alpha)^2/(12\alpha) & 1/2\le\alpha\le1.
\end{cases}$$

For a single circuit and a density distortion of at most 10%, the bound falls from 6.67 percentage points at $L=6$ to 6.25 at $L=12$ and 5.625 at $L=24$. The unrestricted measurable optimum is five points. This formula does not optimize over protocols with zero winding.

## The unavoidable part of a circuit

Lift the curve to arclength on the unwrapped hexagon. Its speed is at most $L$ almost everywhere, since only one coordinate varies in each edge interior, and the derivative vanishes almost everywhere on time spent at a vertex. The net displacement is $6w$. For every nonnegative continuous test function on the hexagon, integrate it along the lift against absolute speed. This dominates the absolute signed integral, which is $|w|$ times its integral over a single circuit by the fundamental theorem of calculus. Hence the occupation law contains at least $\alpha$ times uniform arclength. The remaining fraction $1-\alpha$, if positive, is a probability law with equal row means, since both the total and the uniform part have that property.

For any row contrast $D=p_i-p_j$, the leakage divided by $\epsilon$ is $\min_c E|D-c|$. Indeed $E[gD]\le E|D-c|$ for every bounded mean-zero density perturbation $|g|\le1$. At a median $c$, choose the sign of $D-c$ and adjust its value on ties to have zero mean. Smooth approximations give the same supremum, as in the [inverse lift construction](SQUARE_TRANSPORT.md#realizing-the-allowed-distortions).

Under uniform arclength each contrast has atoms of weight $1/6$ at both endpoints and density $1/3$ on $(-1,1)$. Its absolute deviation about $c$ is $2/3+c^2/3$ for $|c|\le1$. In the remaining law, the sum of the three absolute contrasts is always two. Choose a pair with $A=E|D|\ge2/3$ in that law. If there is no remaining law, any pair works.

Put $s=|c|\le1$, reflecting the contrast if needed so the center is positive. Since $ED=0$, the negative half carries absolute mass $A/2$, hence has probability at least $A/2$. On that half the deviation increases by $s$. Elsewhere it drops by at most $s$. Together with Jensen's inequality this gives

$$E|D-s|\ge\max\{s,A-(1-A)s\}\ge\max\{s,2/3-s/3\}.$$

Mix these bounds with weights $\alpha,1-\alpha$. The minimum is attained at $s=\min(1/2,(1-\alpha)/(2\alpha))$. Substituting gives the stated formula.

## Attaining the bound

Travel every edge at speed $L$, making $|w|$ circuits in the selected direction. Divide the unused phase length equally among the midpoints of three alternating edges, with equal pauses on successive circuits. These three triples are a cyclic orbit of $(0,1/2,1)$. For every row pair their contrast law, after a possible sign change, is $-1$ with probability $1/3$ and $1/2$ with probability $2/3$. Its deviation is exactly $2/3-s/3$ for $0\le s\le1/2$. Thus the same schedule attains all three bounds and the nominal message probability is one half on each row.

## A change of winding costs coordination

Allow a continuous deformation of the probability rule through the full cube, with different winding numbers at the two perfect endpoints. Some intermediate triple must lie on the diagonal where all row probabilities agree. Otherwise subtracting the minimum and dividing by the range gives a continuous deformation within the hexagon, contradicting winding invariance.

For a fixed phase let $R=\max_i p_i-\min_i p_i$. The [weighted game bound](SquareAdvice.lean) applied to both bits gives conditional loss at least $(1-R)/9$ since the two minimum row weights sum to $1-R$. In particular the diagonal costs at least $1/9$ there. If all intermediate rules retain the Lipschitz limit $L\ge1$, then at distance $u$ from that phase the range is at most $2Lu$. Integrating the resulting triangular lower bound against uniform phase gives mean loss at least $1/(18L)$ at some stage. This is a lower bound, with no assertion of optimality for the transition.

The [exact implementation](square_slew.py) and [tests](test_square_slew.py) integrate the actual linear pieces and locate medians from point masses and continuous intervals. They check both winding directions, continuity, legal probabilities, speed, nominal privacy and the value on 36 schedules. The general proof above is written mathematics. It concerns an information channel in a classical game.

[A second phase](SQUARE_SWEEP.md) lets different slices change winding at different stages. With a fixed maximum-distance Lipschitz budget, the attainable peak loss drops to order $1/L^2$ and a matching order lower bound holds in every finite dimension above one and for countably many phases under the stated continuity assumptions.
