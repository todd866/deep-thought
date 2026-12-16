# Privacy under smooth reversible changes of phase

Consider one round of the [binary message magic square](SQUARE_ADVICE.md). The shared state is a uniform phase on a circle of circumference one. Private coins are independent. Alice sees her row and sends one bit. Bob sees the bit and his column. The questions are independent and uniform. Require perfect play and independence of the bit from the row at the nominal uniform preparation.

Before the questions, apply a common smooth orientation-preserving circle diffeomorphism to the phase. Both players see only the resulting phase and use the same fixed protocol as before. Allow any resulting density between $1-\epsilon$ and $1+\epsilon$, with $0<\epsilon<1$. Define leakage as the largest absolute difference in the probability of sending one between any two rows. This is total variation for a binary observation. It does not measure Shannon information.

**The smallest possible worst-case leakage is $\epsilon/2$.** Two distinct conditional message rules alone incur $\epsilon$. The better construction uses three equally weighted roles. The bounds are suprema over smooth maps and hold even if the phase displacement is capped at $\epsilon/4$ turn. No states have to merge.

## Realizing the allowed distortions

Write the new density as $1+\epsilon g$, with $|g|\le1$ and $\int g=0$. For smooth periodic $g$, use the inverse lift

$$S(y)=y+\epsilon\int_0^y g(t)\,dt-c.$$

It satisfies $S(y+1)=S(y)+1$ and $S'>0$. Thus $T=S^{-1}$ sends the uniform phase to the prescribed density. The primitive of $g$ has oscillation at most $1/2$ since the integral of its positive part is at most $1/2$. Center the displacement with $c$ and both maps move points by at most $\epsilon/4$. For a bounded measurable $g$ use periodic smoothing by nonnegative unit-mass kernels approaching a point. This preserves the bound and mean and gives convergence in integral norm. Against any bounded channel the same supremum is therefore obtained.

## Lower bound for arbitrary response rules

Let $p_i(y)$ be Alice's probability of sending one on row $i$ at observed phase $y$. For almost every phase there must be a row excluding bit zero and a row excluding bit one. Otherwise some bit could be sent on all rows, allowing one legal reply on each row and column with perfect agreement, contrary to the [parity obstruction](SquareLocal.lean). Thus the three probabilities are a permutation of $(0,t,1)$.

Nominal privacy says each $D_{ij}=p_i-p_j$ has mean zero. We may therefore use $g=D_{ij}$ in the supremum, giving a row contrast $\epsilon\int D_{ij}^2$. At each phase,

$$\sum_{i<j}D_{ij}^2=1+t^2+(1-t)^2=\frac32+2(t-\frac12)^2.$$

Some pair has mean square at least one half. Perfect play persists under all these changes because the new law is absolutely continuous relative to the old one. The same lower bound applies to the first message of any perfect multi-round protocol with nominal privacy and this phase as its only shared source.

## Attainment and rigidity

Divide the circle into three equal sectors. Assign cyclic rotations of $(0,1/2,1)$ to the rows. Alice samples the indicated Bernoulli probability. For bit $b$, Bob puts the [single disagreement](SQUARE_ADVICE.md#the-least-likely-row) on the row whose probability of one is $1-b$. That row never sends this bit. For each ordered pair of rows the contrast, up to sign, is 1 on one sector and $-1/2$ elsewhere. Its integral against $g$ is $3/2$ times the integral of $g$ on that sector, of absolute value at most $1/2$. This attains the lower bound in the supremum.

At equality $t=1/2$ almost everywhere and every pair has mean square $1/2$. Consequently $|D_{ij}|=1$ on exactly one third of the phase space. If $D_{ij}$ takes both $1/2$ and $-1/2$ on sets of positive measure, increase $g=D_{ij}$ slightly on the first set and decrease it on the second with equal total change. This strictly increases $\int gD_{ij}$ while preserving the constraints. Hence each pair has just one sign on its half-magnitude set. Zero mean forces the opposite sign on its unit-magnitude set. Orient the three contrasts as $D_{01},D_{12},D_{20}$. Their sum is zero pointwise. Wherever one has magnitude one the other two must have the same sign, so all three half-magnitude signs agree. This leaves the two cyclic orientations, with equal weights on their three rotations. The sectors need not be contiguous.

For a protocol with just two message probability vectors, nominal privacy makes their centered contrasts negative multiples of each other. Both vectors have range one, forcing equal weights and opposite contrasts. The extreme row pair then has contrast $+1$ and $-1$ on equal masses. Its worst leakage is $\epsilon$. A fixed translation of a uniform phase gives zero leakage for either design.

## A reversible control with a hidden coordinate

On a cylinder with real auxiliary coordinate $z$, the map $(x,z)\mapsto(T(x),z/T'(x))$ is invertible and has Jacobian determinant one. It induces the same observed phase distortion while preserving area in the extended space. This is a kinematic construction. It assumes no particular energy budget or device. It shows why invertibility, preservation of full phase-space volume and preservation of an observed marginal are separate conditions.

[Exact checks](test_square_transport.py) verify the [finite strategies](square_transport.py), the extreme sector weights, inverse-lift displacement and both optimal orientations among multisets of six equally weighted sector rules. The general smooth statements are written proofs. The [earlier separation theorem](SQUARE_PRECISION.md) allows much stronger perturbations and concerns arbitrary initial supports. This result quantifies leakage specifically for the uniform circle.

[Continuous phase rules](SQUARE_SLEW.md) give an exact tradeoff between winding, probability rate limits and leakage. Changing the winding continuously incurs a positive mean loss at some intermediate stage under a fixed rate limit.
