# Which oscillator banks can calibrate one another?

Use the [three-tick experiment](SQUARE_MEMORY.md) on a finite graph. Each vertex is a two-mode bank with its own fixed unordered magnitudes $x_i,y_i$ in $[0,1)$. An edge supplies a population law of paired three-bit words, obtained in separate runs for that pair. Initial phases and targets are independent conditional on the two signed return displacements $h_i,h_j$. Each displacement is smaller in absolute value than the bank's shortest subinterval. Speeds may differ and vary arbitrarily between runs. Require $h_i h_j\ge0$ with positive probability of simultaneous motion and no opposite motion. All means $m_i=(x_i+y_i)/2$ must be positive. Set $r_i=(x_i^2+y_i^2)/2$.

**A connected graph guarantees recovery of every bank's unordered magnitudes for all such preparations exactly when it contains an odd cycle.** A triangle suffices. A square can leave a continuous family indistinguishable even if the reader retains every paired word probability.

## Extracting an edge without knowing either speed

Use indicators of word events and form the following statistics at each bank.

$$D=8[101]-12[110],\quad H=4[110],\quad R=1-16[11*].$$

For fixed return displacement $h$ their conditional expectations are $hm,|h|,r$. Indeed 101 has probability $(3|h|+hm)/8$ by the crossing calculation. Two initial hits have probability $(1-r)/16$ by independence of the first two slots. After two hits the target has returned to the original sign. To miss at the third tick the first phase must exit its original interval, a length $|h|$ for either starting sign. Averaging the intervening opposite hit gives $P(110)=|h|/4$.

Conditional independence therefore gives an observable product

$$p_{ij}=\frac{E[D_i D_j]}{E[H_i H_j]}=m_i m_j.$$

The denominator is positive by hypothesis. If signs can disagree the ratio acquires the factor $E[h_i h_j]/E[|h_i h_j|]$, which can vanish. An edge with a tiny denominator can be poorly conditioned. These are exact law statements.

## What cycles determine

A triangle fixes $m_i^2=p_{ij}p_{ki}/p_{jk}$. In general choose a root and write its mean as $u$. Along a spanning tree, use $m_j=p_{ij}/m_i$ to express every mean as $c_i u^{s_i}$ with positive $c_i$ and alternating $s_i=\pm1$. An edge joining equal signs determines $u^2$. Such an edge exists precisely when the graph contains an odd cycle. Each bank's squared magnitudes are then the roots of

$$T^2-2r_iT+(2m_i^2-r_i)^2.$$

An edge joining opposite signs must satisfy $p_{ij}=c_i c_j$. On a square this requires $p_{12}p_{34}=p_{23}p_{41}$. Multiple odd cycles must agree on the root square. [The solver](square_network.py) detects both types of contradiction and checks $m_i^2\le r_i\le2m_i^2$ for determined means. These checks are necessary. They cannot certify the full physical model or diagnose which assumption failed.

## Why every answer can still leave a free parameter

For a bipartite graph multiply means on one side by $t>0$ and divide those on the other by $t$. This preserves all products. To show that the **entire observed law** can agree, choose a fair common sign and fixed small speed for each independent edge run. At fixed $r$ and speed the word distribution depends on the signed mean only linearly. Explicitly set

$$U=3|h|/4,\quad V=(|h|+hm)/8,\quad W=(3|h|+hm)/8,\quad Z=(1-r)/16.$$

In binary order 000 through 111 the probabilities are

$$((9+r)/16-U,\ U,\ 1/8+V,\ Z-V,\ 1/4-Z-W,\ W,\ |h|/4,\ Z-|h|/4).$$

These follow by splitting the first phase at the two interval boundaries and their translated copies. In particular 001 requires entry into the original target after a middle miss, giving $U$. For 011 the middle hit selects the opposite target, whose final phase must lie outside the translated original interval. The resulting probability is $Z-V$. The other cells follow from the first two bits and the probabilities above.

Multiplying the two conditional laws and averaging over a common fair sign cancels all linear terms. Only the product of the two means remains alongside the second moments and speeds. Fix $r_i$ and vary the two magnitudes as $m_i\pm\sqrt{r_i-m_i^2}$. Starting with strictly positive distinct interior magnitudes and strict speed margins, all small changes of $t$ remain feasible. The edge laws are identical throughout that interval. This proves failure of guaranteed recovery. Particular boundary data or additional sign information may remove this freedom.

For a concrete square alternate $(0.3,0.4)$ and $(0.48,0.14)$ at speed $1/10$. Both have $r=1/8$. Swapping all assignments preserves every edge law. Adding a diagonal separates the assignments. [Exact tests](test_square_network.py) compare the full paired laws, the triangle with unequal varying speeds, inconsistent cycles, opposite signs and zero simultaneous motion. The graph argument is a written proof.

[The interval detector](SQUARE_INTERVALS.md) gives independently checkable contradictions or assignments with measurement tolerances, including conflicts that require traversing a bridge twice.

The [weighted ring comparison](SQUARE_RING.md) relates the sensitivity of log-product inversion to the optimal coordination loss in a separate game on the same edges.
