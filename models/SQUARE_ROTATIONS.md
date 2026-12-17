# A reversible oscillator bank can hide a Cantor set forever

Replace the fresh draws in the [unequal-rate model](SQUARE_RATES.md) by a finite bank of reversible harmonic oscillators. Keep the same countable family of interval lengths and target weights. The number of oscillators $N$ and the number of possible target labels are distinct resources.

* With rational common phase drift relative to the detector, some Cantor family of preparations has identical bit laws at **all** observation lengths, even with gaps between readings.
* With irrational relative drift, every pair in the constructed switch family can be distinguished by the probability of two hits at a suitable lag. Every bounded observation horizon still misses a Cantor family.

These statements compare exact laws over independent initialisations. They require a known clock and fixed detector intervals, and the second allows two gated readings with no intervening target updates. They give no test of irrationality at finite precision.

## Dynamics and measurement

Choose independent uniform unit complex numbers $u_0,\ldots,u_{N-1}$ once per run. Initialise oscillators by
$$c_k=N^{-1}\sum_{j=0}^{N-1}u_j e^{-2\pi i jk/N},\qquad
c_k(t)=c_k e^{2\pi i(k/N+\delta)t}.$$
Time reversal negates the elapsed time. Orthogonality of roots of unity gives $\sum |c_k|^2=1$ and, at integer ticks,
$$\sum_k c_k(t)=e^{2\pi i\delta t}u_{t\bmod N}.$$
Thus the first $N$ consecutive readings see independent uniform phases. Later visits to a slot see a translated copy of its initial phase. This initialisation correlates the Fourier coefficients. The conserved squared norm does not by itself specify a thermodynamic cost.

Partition a turn into adjacent intervals of lengths $q_i$ in fixed order. Split each into a first subinterval of length $a_i$ and a second of length $b_i$, with $a_i\ge b_i$ and $a_i b_i=z_i$. Draw a hidden target index using $w_i$ and a fair starting sign. On each requested reading record whether the phase lies in the targeted subinterval and switch signs after a hit. The oscillators do not respond to the recorder. In particular reversibility is claimed for the bank alone. A detector rotating at the same extra rate as the bank would cancel $\delta$.

## Repetition creates a permanent ambiguity

When $\delta=0$, the first $N$ word law determines every longer word law. Given a target index, each slot belongs to the first subinterval, the second, or neither with probabilities $a,b,1-q$. All future answers are functions of these $N$ categories and the starting sign. After averaging the sign, every answer-word probability conditional on that index is a symmetric polynomial in $a,b$ of degree at most $N$. The [mixed-moment calculation](SQUARE_RATES.md) recovers its average from the first $N$ law. This applies even if the recorder chooses future times from earlier bits.

For rational $N\delta$ of denominator $M$, each slot visits $M$ equally spaced shifts. Restrict attention to target intervals with $q<1/M$. The shifted copies of that interval are disjoint. Each slot can now be classified by a shift and subinterval, or by missing all copies. The probabilities are $M$ copies each of $a,b$ and a remainder $1-Mq$. The same degree-$N$ argument applies to these indices, regardless of how many times each slot is revisited.

Fix the earlier blocks in the countable construction and vary the switches independently in every block $d$ large enough that $d\ge N$ and every rate there is below $1/M$. Each switch preserves all mixed moments through weighted degree $N$ within its own block. This proves equality of all finite word laws and hence of the entire infinite transcript law. The freely varying tail is a Cantor set. The same reasoning works for **any** drift up to a fixed tick deadline, using the smallest positive circular separation of the finitely many distinct shifts in each slot, or one for a single shift.

## Two gated readings expose the hidden split

Read only at ticks zero and $kN$. Put $t$ equal to the circular distance of $kN\delta$ from zero. For $0\le t\le1/2$ and $q\le1/2$ the two-hit probability conditional on one target index is
$$g(t)=\tfrac12\max(0,\min(t,b,q-t)).$$
For a positive shift, intersect the first interval with the second translated back by $t$. The other ordering contributes no length. Negative shifts exchange their roles. The factor one half accounts for the starting sign. All rates in the countable construction satisfy the length bound.

Let $d$ be the first block at which two switch sequences differ. Write $B=B_d$. The largest rate in that block is $Q=B(2-1/d)$. For its two possible products the larger subinterval has lengths
$$A_\pm=(Q+\sqrt{Q^2-4z_\pm})/2,\qquad z_+=B^2/16,\quad z_-=B^2/8.$$
Here $A_+>A_->Q/2$. All other subintervals in the block are shorter than $A_+$ by strict monotonicity of the larger root in the rate at fixed product. All later rates are below $B$ and hence below $A_+$ for $d\ge2$. For $d=1$ the next maximum is $0.15<A_+$.

Choose $t$ just below $A_+$, above $A_-$, all other subinterval lengths in the block and all later rates. Earlier blocks cancel. Later blocks contribute zero. For any other index in block $d$, both preparations give the same $\max(0,q-t)/2$. At the largest index the absolute difference after weighting is $w(A_+-t)/2>0$. This persists on an open interval.

For irrational $N\delta$ some positive integer multiple lands at a circular distance in that interval. Indeed a pigeonhole partition yields nonzero multiples arbitrarily close to zero, and repeated steps of either sign with that spacing cover the circle to within that spacing. Thus a suitable gated lag separates each pair, although no bounded collection of lags works for the whole family.

## Checks and controls

For $N\delta=\sqrt2-1$, certified choices of $k$ for first differing blocks 1 through 6 are respectively 27, 10, 273, 1002, 1282 and 2815. These are sufficient lags, with no claim of minimality. [The calculator](square_rotations.py) encloses each irrational shift using integer square roots and compares endpoints by squaring. [Tests](test_square_rotations.py) also integrate rational phase cells directly.

At $N=2$ with two equal rates and weights, compare $(0.3,0.4)$ and $(0.5,0)$. Their first two bit laws agree. At zero drift all later records agree. At ticks zero and two, drift $1/20$ turn per tick still leaves the pair indistinguishable. Drift $1/8$ separates them. This finite pair can separate under rational drift because the permanent ambiguity result concerns a sufficiently small tail of the countable model.

The construction uses engineered initial phases, an external sampling schedule and a countable detector partition. It establishes a mechanism for relative motion to alter observability. It does not derive phase locking, irreversible measurement or the dimensionality of spacetime.

[A middle reading at the first return](SQUARE_DIRECTION.md) detects small signed drift that two readings miss. Averaging opposite directions can erase the entire distinction through a fixed deadline.
