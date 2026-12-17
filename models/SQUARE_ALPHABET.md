# Two rational readings can force an entire infinite chain

The [first rigid chain](SQUARE_CHAIN.md) used increasingly precise diagonal readings. Two distinct readings suffice. At a common relative tolerance of $1/3$, every finite subsystem admits a strictly feasible solution, yet the full countable system has exactly one solution. Its readings come from a single reversible rotation. Only linearly many distinct length-$n$ patterns occur.

## A rotation writes the constraints

Let $y_j$ be $(5/4)(3/2)^j$ reduced by a power of three into $[1,3)$ for each integer $j$. In log coordinates this is rotation by $\log_3(3/2)$ turns. This number is irrational by unique factorisation. Neither forward nor backward iterates hit 1 or 2 because of the factor 5. They cannot hit $\sqrt2$ because they are rational. Both tails are dense. Indeed the pigeonhole principle gives arbitrarily small nonzero circular steps among positive multiples, and the successive multiples of such a step approach any desired point. The same argument applies backwards.

Write $P=1/32$ and $Q=3/32$. A reading $p$ allows the closed product interval $[2p/3,4p/3]$. The following are all the rows.

| Product | Reading |
|---|---|
| $m_{2j}m_{2j+1}$ | $P$ if $y_j<2$, otherwise $Q$ |
| $m_{2j+1}m_{2j+2}$ | $Q$ |
| $m_{2j}^2$ | $Q$ only when $y_j<\sqrt2$. Omit this row otherwise. |

The placement of the diagonal rows is observable information. Counting it gives three local symbols, corresponding to the three intervals cut out by $\sqrt2$ and 2. For length $n$ the translated partition boundaries give at most $3n$ points on the log circle. They cut it into at most $3n$ open arcs, each carrying a single word. Our orbit avoids the boundaries. Thus the list of permitted local patterns has zero exponential growth rate. It is aperiodic because no nonzero rotation preserves the individual partition arcs and both tails are dense.

## Global uniqueness and finite slack

Use $t_{2j}=4m_{2j}$ and $t_{2j+1}=1/(4m_{2j+1})$. Put $Y_{2j}=y_j$ and $Y_{2j+1}=y_{j+1}$. The adjacent constraints say exactly

$$1\le \frac{t_{i+1}/Y_{i+1}}{t_i/Y_i}\le2.$$

Indeed on the first edge the lower ratio for $t_{i+1}/t_i$ is $3/2$ or $1/2$, exactly the two rotation multipliers. On the second edge it is one. Hence $v_i=t_i/Y_i$ is nondecreasing. At each diagonal site $1\le t_{2j}\le\sqrt2$.

In the negative tail take diagonal sites with $y_j$ tending to 1 from above. Their lower bounds force every $v_i\ge1$. In the positive tail take diagonal sites with $y_j$ tending to $\sqrt2$ from below. Their upper bounds force every $v_i\le1$. Therefore $t_i=Y_i$ at every site. These values give a solution, with all original means strictly between zero and one.

In any finite window set $v_i=1+\eta i$ for sufficiently small positive $\eta$. Adjacent ratios become strictly between one and two and the finitely many diagonal inequalities keep their strict margins. Thus the finite log solution set has full dimension even though **every adjacent row is tight in the unique infinite solution**. It follows that $1/3$ is also the least feasible tolerance for the infinite network. Any smaller tolerance would make every row strict at $1/3$. With only one repeated positive reading $p$, the constant solution $\sqrt p$ has uniform slack at every positive tolerance, so two distinct readings are minimal in this model.

## A restriction on when this can happen

Suppose instead that after a common rescaling of the means, all log endpoints are integer multiples of one positive grid spacing. Then in any feasible network **each globally forced endpoint equality follows from finitely many rows**. In particular a full-dimensional family on every finite subnetwork cannot collapse to one point on the infinite network.

Measure logs in grid units. On the signed graph of the [geometry detector](SQUARE_FREEDOM.md) a feasible assignment gives potentials $D(i^\pm)=\pm\log m_i$ in these units, satisfying difference inequalities with integral bounds. Round every potential down. The inequalities survive because the bounds are integers. Antisymmetrise by taking $(\lfloor D(u)\rfloor-\lfloor D(-u)\rfloor)/2$. The reflected arcs ensure feasibility by averaging. The new assignment lies on a half-grid. Every slack inequality has margin at least one half.

Retain the active arrows at that assignment. If an active arrow $u\to v$ has a directed return path, the resulting finite cycle forces its equality. Otherwise let $R$ be the vertices reachable from $v$, including $v$. The function $-1_R$ is nonincreasing along active arrows and decreases strictly from $u$ to $v$. Adding its reflected negative gives an antisymmetric displacement still strict on that arrow. It has absolute value at most one, so scaling it by any positive factor below $1/4$ preserves all slack inequalities simultaneously. This disproves global forcing of that endpoint. The same construction starting from a signed vertex separates it from its opposite unless the two are mutually reachable, in which case finite paths fix its value.

In the two-reading construction the endpoint ratios include 2 and 3. Their logarithms cannot lie on a common grid. Rational input alone therefore provides no finite guarantee of detecting global rigidity.

[Generator and rational witnesses](square_alphabet.py) and [tests](test_square_alphabet.py) check a 481-variable restriction, construct strict alternatives and independently run the finite geometry detector. The countable proof and the grid criterion are written arguments. The rotation selects static constraints. No relaxation dynamics or physical locking mechanism is assumed.
