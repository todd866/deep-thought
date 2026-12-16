# One Bell pair and a projective measurement per question

The [six-cell plan](REPLAN.md) attains the exact uniform magic-square value

$$
p_* = \frac23+\frac{\sqrt3}{6} \simeq 95.534\%
$$

when each player has one half of a Bell pair and uses a projective measurement on that qubit followed by classical processing. Shared classical randomness and matching classical labels are free and independent of the questions. This covers players who first read the copied bit locally after a balanced one-bit write, then use the intact pair. Joint measurements on the intact qubit and another local system can induce general qubit measurements. The upper bound below does not cover those.

The same bound holds when the effects of the measurement for each question commute with one another. Diagonalize that question's effects together. Their diagonal entries for each basis vector are nonnegative and sum to one. Measuring the basis first and sampling a reply from those entries reproduces the measurement probabilities on every input, including joint correlations with a remote measurement. In particular two effects always commute because they sum to the identity. The bases may differ across questions.

After a balanced one-bit copy, condition on the matching classical label. If a player uses a joint measurement on the label and surviving qubit, compress its effects to the two-dimensional subspace with that label fixed. The compressed effects need not commute even if the original measurement was projective. **Beating this ceiling in that preparation requires at least one question in one occupied block with at least three nonzero effects that do not all commute.** This is a necessary condition. No improvement with such a measurement is asserted.

In fact **both players** would have to exceed the commuting restriction in the same occupied block to beat the bound. The one-sided argument below permits the other player arbitrary qubit measurements.

## From reply menus to a cycle

Fix all classical random tapes. A projective measurement in dimension two has at most two nonzero orthogonal output spaces. The two resulting triples have the same required parity. Hence they either agree everywhere or differ in exactly two positions. Identical triples make a deterministic line. On a varying line each changing bit is fair because the local state is maximally mixed.

Mark the varying entries on each player's grid. A fixed disagreement costs one certain loss. If the marks differ, their symmetric difference has even size and at least two entries. Each such entry loses with probability one half. Both cases cap the score at 8/9.

Suppose the marks match and every fixed cell agrees. Regard the rows and columns as vertices and each marked cell as an edge. Every vertex has degree zero or two. The graph cannot be empty by the parity contradiction. A simple bipartite cycle needs at least four vertices, so the six available vertices allow just one cycle, of length four or six.

The product of all Alice's base signs is positive and Bob's is negative. Fixed cells cancel. The cycle therefore has negative sign product. Reversing the directions used by a vertex and interchanging its outcome labels moves the minus signs without changing the strategy. Following a path around the cycle puts the only minus on the closing edge.

[Enumeration](square_menus.py) gives a check independent of the graph argument. Each line has four legal words and ten unordered pairs with repetition. The million menu combinations split as follows, testing for a fixed conflict first.

| First applicable case | Combinations | Best possible upper bound from this test |
|---|---:|---:|
| A fixed conflict | 821,704 | 8/9 |
| Different marks | 178,176 | 8/9 |
| Four-cycle | 72 | 93.49% |
| Six-cycle | 48 | 95.53% |

These are counts of menus, not probabilities of their occurrence. [Tests](test_square_menus.py) verify that every surviving menu permits any chosen location for the closing minus sign.

## The geometry forced by the score

For the Bell state $(|00\rangle+|11\rangle)/\sqrt2$, expansion gives $\langle A\otimes B\rangle=\operatorname{tr}(A^T B)/2$. A varying qubit observable is a traceless Hermitian involution. Transposing Alice's matrices and using the real trace inner product therefore gives unit vectors with the required dot products.

For a four-cycle the signed correlation sum is $(x+y)\cdot a+(x-y)\cdot b$. The parallelogram identity and Cauchy–Schwarz bound it by $2\sqrt2$. Five certain matches then give at most $(7+\sqrt2)/9$. The [four-cell construction](REPLAN.md) attains this.

For a six-cycle write the successive directions as $x,a,y,b,z,c$. Its signed correlation sum is

$$
S=(x+y)\cdot a+(y+z)\cdot b+(z-x)\cdot c,\qquad p=(12+S)/18.
$$

[SquareCeiling](SquareCeiling.lean) checks the following exact identity for unit vectors in any real inner product space.

$$
36\sqrt3(p_*-p)=
\|x-y+z\|^2+
\|x+y-\sqrt3a\|^2+
\|y+z-\sqrt3b\|^2+
\|z-x-\sqrt3c\|^2 .
$$

All four terms are nonnegative. At equality $y=x+z$, so $x\cdot z=-1/2$. The other three directions are the indicated normalized sums and difference. This forces the six directions into one plane at successive angles of 30 degrees, up to relabelling and a common orthogonal transformation. Conversely these directions attain equality. On a single such cycle, a deficit of $\epsilon$ bounds each displayed residual norm by $\sqrt{36\sqrt3\,\epsilon}$.

Mixtures obey the same ceiling by averaging. A high average alone does not force every trial close to the six-cycle geometry. If a fraction $q$ of the plans are outside that class, averaging gives $q\le(p_*-p)/(p_*-(7+\sqrt2)/9)$.

## Allow one player any qubit measurement

Fix Bob's projective plans and optimize Alice's replies one row at a time. The argument also works with the players interchanged and reversed parity conventions. Score a cell by its expected product of signs, so the win rate is $(9+S_{\rm total})/18$.

Let $k$ count how many Bob entries in a given row vary. After conditioning on each of Alice's outcomes, the remote qubit has a Bloch vector of length at most one. The weighted mean of these vectors is zero because the initial remote state is maximally mixed. A varying Bob entry with direction $b$ thus has conditional expectation $b\cdot v$ for conditional vector $v$. Fixed entries have expectation equal to their sign.

* **Zero.** A deterministic best reply suffices.
* **One.** Matching both fixed entries forces a unique sign for the remaining entry. Always playing this triple scores two in expectation. For any conditional state this triple scores at least one. Any other legal triple sacrifices at least one fixed match, so scores at most one. This case alone costs at least one unit of correlation, capping the total at eight.
* **Two.** Match the fixed entry. The other signs must have some product $\eta$ and give a contribution at most $\|b_1+\eta b_2\|$. Missing the fixed entry scores at most $-1+2=1$ in total. Measuring along the transposed direction of that signed sum and choosing opposite replies on opposite outcomes attains $1+\|b_1+\eta b_2\|$ on the Bell pair. If the sum is zero either direction works.

If none of the rows has three varying entries, these replacements give a projective optimum against Bob. Otherwise each Bob column contains a varying entry, hence exactly two. The total number of varying entries is six. The row counts must be $(3,2,1)$ or $(3,3,0)$ up to order. The first case already loses a unit.

For a fully varying row, let $s$ run over the four legal triples. Set $w_s=\sum_j s_j b_j$. If Alice announces $s$ with probability $p_s$ leaving Bob in conditional state $v_s$, the row correlation is $\sum_s p_s w_s\cdot v_s$. Subtract the weighted mean of the $w_s$ without changing the result. Weighted Cauchy–Schwarz bounds its square by

$$
\frac12\sum_{s,t}p_sp_t\|w_s-w_t\|^2
\le 8\left(1-\sum_s p_s^2\right)\le6 .
$$

Distinct legal triples differ in two signs, so their vector distance is at most four. Thus $(3,3,0)$ gives at most $2\sqrt6+3<8$. These two exceptional patterns cannot beat even the classical optimum. In either orientation, the player restricted to projective measurements can also use arbitrary classical randomness. Conditioning on those random tapes only enlarges the other player's options.

This one-sided extension is a mathematical argument outside Lean. The [two-sided argument](QUBIT.md) uses a different reduction to bound general qubit measurements on both sides.

The Lean file checks the vector bounds, deficit and equality conditions. The projective reduction and conversion from matrix observables above are mathematical arguments outside that file. The actual two-Bell-pair experiment uses a larger resource. This ceiling provides a comparison for a deliberately restricted preparation.

```sh
python3 -B models/square_menus.py
python3 -B -m unittest models.test_square_menus
```
