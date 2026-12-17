# Private cue, rotating plane

In the [pair-cue game](SQUARE_CUE.md) let Bob choose a separate plane for each private cue. Alice sees only the edge and sign. The plane still contains all three settings for a given cue. Let $h$ be the best probability of guessing the edge from the cue and requested vertex, including any shared classical coins.

**The fixed-plane formula remains exact for this budget.** The maximum score is $P+(Q-P)\min(1,3(h-1/2))$. Here $P=(5+\sqrt3)/8$ and $Q=(2+\sqrt2)/4$. Rotation can change the geometry without improving this tradeoff.

## A loop of ordered frames

Use the [balanced two-edge part](SQUARE_CUE.md#why-hiding-the-cue-changes-the-answer) of the channel. Each edge $ij$ occurs equally often under a cue centered at $i$ or $j$. Pre-sample one cue per center according to its conditional weights, independently of the tested edge. This works because each such cue has equal likelihood on its two supported edges. Fix the samples. Write $u_i$ for the axis of center $i$ and $v_{ij}$ for the axis of leaf $j$ in that frame.

For an edge take the following unit vectors in the direct sum of two copies of real three-space,

$$
S=(u_i,v_{ij})/\sqrt2,\quad T=(v_{ji},u_j)/\sqrt2.
$$

Express success as $1/2+(\sqrt2/4)F$. For this edge $F$ is bounded above by $(S+T)\cdot R/2$ for a unit vector $R$ whose two components are orthogonal. Indeed with averaged Bob axes $A=(u_i+v_{ji})/2$ and $B=(v_{ij}+u_j)/2$ the operator norm bound gives $F≤(‖A+B‖+‖A-B‖)/(2\sqrt2)$. Choose unit directions $x,y$ along the sum and difference (arbitrary for zero) and put $R=((x+y)/2,(x-y)/2)$. This realizes the upper bound. It uses Alice's ignorance of the cue.

## Rounding the frames

Replace each leaf by the nearest signed perpendicular to its center in its own plane. Denote the adjusted vectors by $S_0,T_0$. Write $α$ for the spherical distance from $S$ to $R$, with one such angle for each of the six incidences. We show that for $α≤π/8$ the distance from $S_0$ to $R$ is at most $2α$.

Let $θ$ be the angle between center and leaf and $a=|θ-π/2|/2$. Apply the orthogonal change of coordinates $(p,q)↦((p+q)/\sqrt2,(p-q)/\sqrt2)$. In these coordinates $S=(\cos(θ/2)U,\sin(θ/2)V)$ for orthogonal unit vectors along the sum and difference, and $R=(x,y)/\sqrt2$. Hence $\cos α≤\cos a$, so $a≤α$ and neither sum nor difference vanishes. Put $W=(U,V)/\sqrt2$ in these coordinates and let $β$ be its angle to $R$. In the original coordinates $W$ adjusts both the center and leaf toward orthogonality by angle $a$ each, symmetrically around their bisector. Its distance to $S_0$ is therefore $a$.

The smaller of the two coefficients of $U\cdot x,V\cdot y$ in $\cos α$ is $(\cos a-\sin a)/2≥1/4$ for $a≤π/8$. Consequently

$$
1-\cos α ≥ 1-\cos a + (1-\cos β)/2.
$$

This gives $β≤π/2$. On $[0,π/2]$ we have $4t^2/π^2≤1-\cos t≤t^2/2$ by concavity of sine on the half interval and $\sin x≤x$. Thus $(a+β)^2≤3(a^2+β^2/2)≤3π^2 α^2/8<4α^2$ for positive $α$, with equality at zero in the final weak bound. This proves the rounding estimate, also for the swapped components of $T$.

## Closing the triangle

Choose one perpendicular $w_i$ per center in its plane and put $F_i=(u_i,w_i)/\sqrt2$. The distance between $S_0$ and $T_0$ on each edge equals the distance between $F_i$ and a signed component swap of $F_j$. Compose these isometries around the triangle. Three swaps leave a signed swap. Its image of $F_1$ is orthogonal to $F_1$ because $u_1$ and $w_1$ are perpendicular. The three edge distances therefore sum to at least $π/2$ by the spherical triangle inequality.

If all six angles are at most $π/8$, rounding gives $2\sum α≥π/2$. Their mean cosine is at most $\cos(π/24)$ by concavity. If any angle exceeds $π/8$, the mean cosine is at most $(5+\cos(π/8))/6$. Both bounds are below $(3+\cos(π/12))/4$: the first follows from $2(1-\cos x)^2>0$ after doubling angles, the second from $2(1-\cos(π/8))>3(1-\cos(π/12))$ by the same quadratic estimates. The balanced score thus loses at least one quarter of $Q-P$.

With the [channel masses](SQUARE_CUE.md#break-any-cue-channel-into-three-types), loss in those units is at least $a+t/4≥a+(b-2c)/4=5/2-3h$. The fixed-plane construction attains the resulting line by time sharing. The [sharp edge estimate](SQUARE_SWAP.md) settles the pre-index budget as well.

[Tests](test_square_turn.py) compute the two-setting optimum directly for 300 independently rotated triples and 300 perturbations of a trine, and check the angular inequalities. With centers 120° apart and leaves at ±105° from their center in the same plane, the balanced score is exactly halfway between $P$ and $Q$. The sharp estimate shows that this midpoint is optimal.
