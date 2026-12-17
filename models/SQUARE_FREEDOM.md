# What survives at the first consistent tolerance?

The [exact radius](SQUARE_RADIUS.md) gives one assignment at the least uniform widening. It leaves open how many others fit. [The geometry detector](square_freedom.py) returns every measurement endpoint forced in all solutions, all fixed labels, and a basis for the remaining motion in log coordinates. Run it on the [interval JSON format](SQUARE_INTERVALS.md) with `python3 -B models/square_freedom.py`.

## Same network and cutoff, different dimensions

Use four positive means, with each entry in the table divided by 16. The last two rows of the input measure squares. All six intervals start at zero width.

| Network | ab | bc | cd | da | aa | dd | Least tolerance | Dimension |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| A | 2 | 4 | 2 | 4 | 3 | 3 | 1/3 | 1 |
| B | 4 | 2 | 4 | 3 | 2 | 2 | 1/3 | 0 |

In A the product identity $(ab)(cd)=(bc)(da)$ forces $2(1+e)\ge4(1-e)$. In B the same inequality follows from $(aa)(bc)^2(dd)=(ab)^2(cd)^2$. At $e=1/3$ taking all means equal to $1/\sqrt6$ fits both networks.

In A the full family is $(t,1/t,t,1/t)/\sqrt6$ with $\sqrt{3/4}\le t\le\sqrt{4/3}$ from the two diagonal bounds. In B the equality fixes the squares at both ends and all three products on the joining path. Positivity leaves a single point. The tolerance and even a particular fitting assignment coincide between the two examples.

## Distinguishing forced equalities from accidental contact

Use any verified assignment at the cutoff. An endpoint is active when equality holds there. The [powered certificate](SQUARE_RADIUS.md) lets us test this with rational multiplication. For a log displacement $h_i$ from that assignment, write $H(i^+)=h_i$ and $H(i^-)=-h_i$.

An active upper endpoint imposes $h_i+h_j\le0$. Draw $i^-\to j^+$ and $j^-\to i^+$. Reverse both arrows for an active lower endpoint. Every arrow requires the value at its head to be at most the value at its tail. A directed cycle therefore forces equality on all its edges in every feasible assignment.

Conversely let $r(v)$ count vertices reachable from $v$, including itself. Along each arrow this count cannot increase, and strictly decreases unless the head can return to the tail. Every arrow $u\to v$ has a reflected arrow $-v\to-u$. Thus $H(v)=r(v)-r(-v)$ is antisymmetric and strictly decreasing on all arrows outside cycles. A sufficiently small positive step along this single direction loosens every unforced active inequality simultaneously while preserving the finitely many existing strict inequalities. This proves completeness. The output field `inward` gives the integer direction. It is a direction, not a proposed unit step.

## Free motions and volume

Keep the original labels and only the forced rows. Every allowed infinitesimal motion within their affine hull satisfies $h_i=-h_j$ along each such edge. An odd cycle forces zero throughout its connected component. Each bipartite component, including an isolated label, contributes one independent alternating direction. The strict point above permits a neighbourhood in this affine hull, so its dimension $d$ is exactly the number of these free components. The feasible set is convex in log coordinates. At the returned assignment some free directions may require first moving inward.

There is also a measurable consequence of this dimension. Fix a bounded log-coordinate box with a relative interior solution strictly inside it. In that box the $n$-dimensional volume at tolerance $e_*+\delta$ is of order $\delta^{n-d}$ as $\delta$ decreases to zero.

For the upper bound each formerly active arrow now permits an increase at most $C\delta$ by smoothness of $\log(1\pm e)$ near $e_*<1$. The return path bounds the opposite increase on every forced arrow. Thus the $n-d$ independent forced equations each have residual of order at most $\delta$. Complete them to linear coordinates and use boundedness in the remaining directions. For the lower bound take a small closed $d$-ball in the strict relative interior inside the box. All log bounds widen by at least a positive constant times $\delta$. Thickening the ball by a sufficiently small multiple of $\delta$ in the perpendicular directions therefore fits. In particular A has cubic volume growth and B quartic in log coordinates.

[Tests](test_square_freedom.py) compare the detector with direct enumeration of ternary movements on 243 patterns of active bounds. They also check distinct assignments landing on opposite unforced endpoints, disconnected equal-strength conflicts, and the two networks above. The general dimension and volume statements are written proofs for finite positive product constraints.

[The infinite chain](SQUARE_CHAIN.md) shows why finite consistency and finite detection of uniqueness are different. Every finite window has full dimension at the common threshold, while the whole chain has one solution.
