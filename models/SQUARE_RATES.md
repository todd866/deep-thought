# Every finite record misses a Cantor set of preparations

Change the [switching experiment](SQUARE_MOMENTS.md) so modes occur at distinct known rates. In a finite or countably infinite family let $q_i>0$ be the probability of drawing mode $i$ per trial, and $w_i>0$ the probability of choosing it as the hidden target at the start of a block. Each list sums to one. The initial target sign is fair. Fresh trial probabilities for the two events of mode $i$ are

$$a_i=q_i(1+x_i)/2,\qquad b_i=q_i(1-x_i)/2,\qquad z_i=a_i b_i.$$

A hit switches the target sign. The reader sees only the bits. Restrict $0\le x_i\le1$ because sign is unobservable. A length refers to the **law** of a block across independent repetitions.

* For $d$ distinct rates, length $d+1$ always identifies every labelled magnitude. This is sharp over choices of rates and weights. Equal rates and equal weights had a $2d$ threshold even after forgetting labels.
* For countably many distinct rates, all finite laws taken together identify every magnitude. In one fixed model each finite length still leaves a copy of the Cantor set inside a single family of indistinguishable preparations.
* In that model, two preparations first distinguishable at length nine require more than $10^{22}$ independent nine-bit blocks for success probability $2/3$ with equal prior odds. Longer blocks are a different experiment.

## What the observations measure

The length-$n$ law is equivalent to the mixed moments $M_{j,k}=\sum_i w_i q_i^j z_i^k$ for $j+2k\le n$. Given a mode, average the two conditional word probabilities over the starting sign. This gives a symmetric polynomial of degree at most $n$ in $a,b$. Pairing monomials reduces them to powers of $z$ times $S_j=a^j+b^j$, with $S_0=2,S_1=q,S_j=q S_{j-1}-z S_{j-2}$. Hence the moments suffice.

Conversely let $P_{k,r}$ be the probability of a prefix of $2k$ hits followed by $r$ misses. Alternation restores the initial target after each hit pair, giving

$$2\sum_{r=0}^j(-1)^r\binom jr P_{k,r}=\sum_i w_i z_i^k S_j(a_i,b_i).$$

For positive $j$, $S_j$ has leading term $q^j$ and all remaining terms have lower $q$ exponent and the same weighted degree. At $j=0$ divide by two. This triangular system recovers the stated moments.

In finite dimension, apply the degree $d-1$ Lagrange polynomial for each rate to $M_{0,1},\ldots,M_{d-1,1}$ to isolate $w_i z_i$. Then $x_i=\sqrt{1-4z_i/q_i^2}$. In countable dimension order the rates decreasingly, possible by positivity and summability. Divide $M_{j,1}$ by $q_1^j$ and let $j$ grow. The tail is bounded by $(q_2/q_1)^j\sum_i w_i z_i$. Subtract the recovered contribution and repeat for each index.

## A fixed infinite model

Group modes into blocks indexed by $d=1,2,\ldots$, with indices $i=0,\ldots,d-1$ within each block. Set

$$B_d=\frac{2}{5}2^{-d},\quad q_{d,i}=B_d(1+i/d),\quad
w_{d,i}=2^{-d}\binom{d-1}i/2^{d-1}.$$

The rate intervals are disjoint. The block totals are $B_d(3d-1)/2$ and $2^{-d}$ respectively, each summing to one across blocks. Give each block one switch. Assign $z$ alternately $B_d^2/16$ and $B_d^2/8$ by index parity, or swap the two values. Both choices are strictly inside $0<z<q^2/4$.

For fixed $k>0$ the change of $z^k$ alternates in sign with constant magnitude. Its contribution to $M_{j,k}$ vanishes for $j<d-1$ by the binomial finite difference of a degree-$j$ polynomial on equally spaced rates. The order $d-1$ difference is nonzero, since each difference lowers degree by one and multiplies the leading coefficient by the old degree and the spacing. Terms with $k=0$ never change. Therefore switching block $d$ first changes the law at length $d+1$, through $M_{d-1,1}$. The prefix of two hits followed by $d-1$ misses witnesses it. For the finite sharpness example use just that block, replacing $B_d$ by $2/(3d-1)$ and its target mass by one.

For any length $n$, fix the switches before $d=n$ and choose every later switch freely. All resulting preparations agree through length $n$. In the product topology this family is homeomorphic to binary sequences. Each coordinate depends on one switch and the first coordinate of each block recovers that switch continuously. Distinct sequences first differ at some block $d$, where length $d+1$ separates them.

## Exact recovery can be unstable

Consider preparations differing only on block $d$. For any length their total variation distance is at most $2^{-d}$ by coupling the target choice. Yet their largest coordinate difference is at least $\sqrt{3}/2-1/\sqrt{2}$, from index zero within that block. Thus even uniform closeness of all block laws does not give continuity of reconstruction in the supremum norm at the all-unswapped preparation.

At the first distinguishing length $N=d+1$ there is a stronger bound. Expand each miss as one minus its event probability. Every term of degree below $N$ cancels between preparations after averaging by the same moment argument. The remaining term for each starting sign is a signed product of $N$ event probabilities bounded by $q_{\max}^N$ within the block. Summing over words and dividing by two bounds total variation by $2^{-d}(2q_{\max})^N$. For $d=8$ this is below $3.18\times10^{-23}$. For $m$ independent blocks a telescoping product bounds total variation by $m$ times that value. Any decision region improves equal-prior success above one half by at most half this distance, proving the stated sample lower bound.

[Exact arithmetic](square_rates.py) and [tests](test_square_rates.py) check the original equal-rate law, mixed-moment inversion, recovery and finite collisions. The infinite construction and statistical bound are written proofs. Sampling rates here are probabilities per draw. No oscillator dynamics or physical time law has been assumed.

[Reversible oscillator sampling](SQUARE_ROTATIONS.md) matches the first N fresh draws and then changes the identification problem. Relative drift and the reading schedule determine which distinctions reappear.
