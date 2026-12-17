# A reversible clock decides when joint access is valuable

The [independent repeat](SQUARE_REPEAT.md) gave ACD 61% success with joint access and 60% locally. Keep the entire single-reading preparation I, conditional on each label. Change only the dependence between the two readings. A five-position clock can make the extra point disappear or grow to five points. Its direction can decide which reading needs the joint measurement.

## A matched four-qubit source

Pick one fair label for a pair of adjacent readings. Choose an initial position uniformly on a five-cycle, independently of the label. Advance by one position modulo five. Conditional on the clock path and label, prepare the two states independently. The clock is private to the source. Its update is invertible. Nothing here requires the preparations or readouts themselves to be reversible.

Use the [four-qubit matrix](SQUARE_BASIS.md) with the following parameters. V gives an X vote and F carries a Y correlation. O is neutral for ACD.

| Symbol | $a_0=a_1$ | x | y | z | c | b |
|---|---:|---:|---:|---:|---:|---:|
| V | 0 | 10 | 0 | 10 | 1 | 0 |
| F | 0 | 10 | 0 | −10 | 0 | 1 |
| O | 10/3 | 0 | 5/3 | 0 | 0 | 0 |

The first two matrices split into positive two-by-two blocks after reordering. The last is strictly diagonally dominant. One V, one F and three O average to preparation I on **all four qubits** for either label. The averages hold at every tick. XX parity dephasing on AB replaces x and z by their average and sets b to zero while preserving c.

| Cyclic order | Local only | Joint first | Joint second | Unrestricted |
|---|---:|---:|---:|---:|
| V F O O O | 60% | 60% | 65% | 65% |
| F V O O O | 60% | 65% | 60% | 65% |
| V O F O O | 60% | 60% | 60% | 60% |
| Independent draws with the same frequencies | 60% | 61% | 61% | 61% |

A timed plan measures the designated reading jointly across A,C,D. The other reading permits local operations and classical communication, including pooling C and D, but no extra entanglement. Only classical outcomes pass between readings. For joint second, the first local vote may be stored classically until the joint readout. With local access only, we even allow quantum memory within each laboratory. After separate XX dephasing on both preparations all entries become 60%.

## The general two-reading law

On A and the logical CD qubit let the conditional state at tick i be $(I+(-1)^s c_i XX-b_i YY)/4$ with nonnegative parameters summing to at most one. The hidden parameters can have any joint law independent of the fair label s. Assume conditional product preparations and equal mean vote strength $c=E[c_1]=E[c_2]$. Define

$$u=E[c_1 b_2],\qquad v=E[b_1 c_2].$$

Both lie between zero and c. In the simultaneous XX, YY basis with outcomes $(x_i,y_i)$ the difference between the two label probabilities is

$$[c(x_1+x_2)-u x_1 y_2-v y_1 x_2]/8.$$

Under joint first, keep the first X vote if its y is positive and otherwise take the second X vote. This gives success $(1+c)/2+v/4$. Reversing the roles gives $(1+c)/2+u/4$. If $u≥v$, agreement of the votes fixes the sign of the difference up to ties. On disagreement the sign follows the second vote when $y_2=+1$ and the first otherwise. Thus joint second already attains the unrestricted optimum. Swapping the readings covers the opposite order. The bonus is exactly $\max(u,v)/4$.

For the upper bound on joint first, even give the entire first basis outcome to both laboratories before their local measurement. This is sufficient because both states are diagonal in that basis and no quantum memory crosses between readings in a timed plan. Conditional on that outcome the unnormalised second difference is

$$[c x_1 I+(c-v y_1)XX-u x_1 YY]/8.$$

On a positive product effect divided by its trace, the absolute X and Y correlations sum to at most one by the unit Bloch vector bound and Cauchy–Schwarz. The same holds for any separable effect. If $y_1=+1$, the constant term therefore determines the sign. Otherwise the best signed discrimination payoff is achieved by measuring XX. Indeed for an observable $aI+bXX+dYY$, the sum of absolute outcome differences of a separable measurement is at most $4\max(|a|,|b|,|d|)$. On each normalised effect the nonconstant contribution lies in $[-m,m]$ with $m=\max(|b|,|d|)$, and its weighted mean is zero. Bound the absolute value by its chord on this interval. This proves optimality for the timed plans.

## The local bound with quantum memory

Apply the [partial transpose certificate](SQUARE_REPEAT.md) with the same K and ordering. For $u≥v$ split the difference table into $A+KBK^t$, using block diagonals $A=diag(H,-H)$ and $B=diag(J,-J)$ with

$$H=\tfrac14\begin{pmatrix}c-u&c-v\\c-u&c+v\end{pmatrix},\qquad
J=\tfrac14\begin{pmatrix}u+v&0\\u-v&0\end{pmatrix}.$$

Both blocks are entrywise nonnegative. Their entries sum to c in total. The local success is therefore at most $(1+c)/2$, attained by one X vote. For $v>u$ transpose the tables and swap u,v. This bound permits arbitrary classical communication and local memory across readings.

The [exact enumeration](test_square_timing.py) checks the marginal calibration, all twenty placements, and the general certificate on a rational grid. A direction effect here is a property of an ordered observation protocol. It supplies no thermodynamic arrow or evidence for a distinct physical time.

[A smooth oscillator source](SQUARE_CHORUS.md) connects the timing gap to phase correlations and gives a four-reading test for intermittent coherence.

[Lean](SquareTiming.lean) checks the optimal signed decision for u ≥ v, the total margin and the dual mass in common integer units. The measurement reduction remains a written argument.
