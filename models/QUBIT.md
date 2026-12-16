# The uniform magic square with one Bell pair

**Claim.** With exactly one shared Bell pair, arbitrary local qubit POVMs and free shared classical randomness independent of the questions, the optimal win probability is

$$
p_* = (12+3\sqrt3)/18 \simeq 0.955342 .
$$

This also gives the exact optimum after a balanced one-bit copy in the [four-branch preparation](SQUARE.md). The reduced state is an equal mixture of two occupied blocks, each a Bell pair with a matching classical label. Any joint local measurement compresses to a qubit POVM in each block. The players can read the label and use the [six-cell strategy](REPLAN.md) in either block. No postselection, communication, extra entanglement or access to the external copy is allowed.

Here is a direct argument for the upper bound. This is a mathematical proof draft. The [projective bound](ONE_PAIR.md) supplies its cycle estimate. [SquareLine](SquareLine.lean) checks the vector energy identity, pairwise bias constraint and the implication from a high line score to a large bias. [SquareRound](SquareRound.lean) checks normalization of a grouped vector, affinity of a cell and the accumulated loss for a separately affine score given its corner and global bounds. [SquareBudget](SquareBudget.lean) checks the loss inequalities, score normalization and final bound conditional on the stated budgets. The operator reduction and assembly of those hypotheses remain mathematical arguments outside Lean.

## 1. Coordinates for a reply

Condition on classical randomness. Restrict to legal replies since replacing an illegal reply cannot turn a win into a loss. Each question has four sign triples $s$ with prescribed product. Write the effect for a triple as

$$
E_s=p_s I+v_s\cdot\sigma,\qquad |v_s|\le p_s,\qquad \sum_s p_s=1,\quad\sum_s v_s=0 .
$$

Here $\sigma$ is the Pauli triple. Transpose Alice's effects to absorb the Bell transpose. If $p_s>1/2$, then $E_s\ge(2p_s-1)I$ since $E_s\le I$. Peel off that weight of the deterministic reply. In the remainder divide by $2(1-p_s)$, so every normalized weight is at most $1/2$. For $p_s=1$ the line was deterministic already. Pre-sample these choices independently for each question before play. By linearity it suffices to bound each resulting plan.

Write the observable for sign $j$ as $m_j I+u_j\cdot\sigma=\sum_s s_j E_s$. Put $d_j=|m_j|$. Its eigenvalues lie in $[-1,1]$, hence $|u_j|\le1-d_j$. A cell with coefficients $(m,u)$ and $(n,v)$ scores correlation $mn+u\cdot v$ by the Bell trace formula. Write $C$ for the sum of the nine correlations. Its win probability is $(9+C)/18$.

With biases $d,e$ the correlation loss from one is at least
$\ell(d,e)=d+e-2de$, hence at least $\min(d,1-d)$ on either side. On each non-deterministic line the four columns $1,s_1,s_2,s_3$ are orthogonal sign vectors of squared norm four. Thus

$$
\sum_j |u_j|^2=4\sum_s|v_s|^2\le4\sum_s p_s^2=1+\sum_j d_j^2 .
$$

Also $d_i+d_j\le1$ for distinct entries. Indeed, choose signs to make their means positive. The two signed bits are both positive on only one legal triple and both negative on one other. Their summed mean is at most twice the largest weight.

## 2. Force the pattern of a projective reply

The six-cell plan wins three cells with certainty, each contributing correlation one. Its other six cells contribute $\sqrt3/2$ each. Thus $C_*=3+3\sqrt3=18p_*-9$. It suffices to consider $C>8.19$ since $C_*>8.19$. Total loss is below 0.81. Every line therefore contributes more than 2.19.

If all three biases on a line are at most $1/2$, their sum is below 0.81, so $\sum |u_j|^2\le1.405$. Each cell correlation is at most $\max(d_j,|u_j|)$ by the opposite observable's norm constraint. If all three maxima use vector lengths, their sum is at most $\sqrt{3(1.405)}$. If one uses a bias, the bound is $1/2+\sqrt{2(1.405)}$. With two or more biases it is at most two. Each contradicts 2.19.

Thus a non-deterministic line has exactly one bias above $1/2$. Mark it fixed and the other two variable. Mark all three cells of a deterministic line fixed. Two different marking patterns would disagree on at least two cells by parity. Each mismatch costs at least $1/2$ by $\ell$. Opposite signs on a fixed cell give nonpositive correlation. Both possibilities are excluded. The matching fixed signs and variable positions therefore give the [signed cycle](ONE_PAIR.md) of a projective plan.

## 3. Bound the gain from exceptional outcomes

On each non-deterministic line let $\delta=1-d_{\rm fixed}$ and put $\delta=0$ on deterministic lines. Write $D$ for their sum over both players. Each variable bias on a line is at most its $\delta$.

Split the four effects according to whether the fixed sign takes its dominant sign or the opposite. Their total weights are $1-\delta/2$ and $\delta/2$. Within either group, the two variable signs have a prescribed product. Divide the signed vector sum for the first variable by the group weight. This gives a vector of length at most one, by $|v_s|\le p_s$. The other variable vector is the same up to the prescribed sign. Ignore any group of zero weight.

For bookkeeping draw each line's group independently with these probabilities. This reproduces the **vector parts** of the variable-cell correlations in expectation by bilinearity. It need not reproduce the full outcome distribution. Give every fixed cell a provisional score of one.

When all groups are dominant, the provisional score is bounded by $C_*=3+3\sqrt3$ from the projective analysis. Indeed the vectors of length at most one are averages of unit vectors, sampled independently by line, and the fixed signs agree. Each such unit assignment gives a legal projective plan. Otherwise the provisional score is at most nine. The probability of any exceptional group is at most $D/2$. Thus the expected provisional score is at most $C_*+0.405D$.

## 4. Pay for the exceptions

Let $F,V$ denote the actual sums of correlation losses on fixed and variable cells respectively. Let $P$ be the sum of products of the two incident $\delta$ values on fixed cells. Let $T$ be the sum of products of the actual absolute biases on variable cells. Restoring the omitted scalar terms and actual fixed scores gives

$$
C\le C_*+0.405D+T-F .
$$

The following constraints include deterministic lines because their deficits vanish.

* $F\ge D-2P$ and $F\ge D/2$. Apply $\ell(1-a,1-b)=a+b-2ab\ge(a+b)/2$ to fixed cells. Each positive deficit occurs exactly once there.
* $2T\le V$ since $a+b-2ab\ge2ab$ for variable biases in $[0,1/2]$.
* $P+T\le D^2/4$. Each cell contributes at most the product of its two line deficits. Sum over the whole grid and multiply the two players' deficit totals.

For $D\le1.2$, average the first two bounds on $F$ and subtract $T$ to get
$F-T\ge0.75D-D^2/4\ge0.45D$.
For $D\ge1.2$, use $F+V\le0.81$ to get
$F-T\ge1.5F-0.405\ge0.75D-0.405\ge0.41D$.
In both cases $C\le C_*-0.005D\le C_*$. The six-cell plan attains the bound.

**Equality.** For a fixed choice of the preliminary random tapes, equality forces $D=0$. Every non-deterministic line then gives one sign with certainty, so at most two triples have nonzero effects. All the remaining measurements are binary and admit the projective simulation in the one-pair argument. A mixture attaining the bound must attain it on almost every component. This conclusion applies after separating deterministic components. Mixing optimal strategies can produce more than two observed replies per question.

[Numerical checks](test_square_budget.py) build four noncommuting rank-one effects per question. Unequal weights produce nonzero scalar terms. At six perturbation strengths the tests compute direct Bell outcome probabilities and independently average the signed vector terms over all 64 group selections. The examples check the reduction and do not establish a universal bound.

The result concerns one **maximally entangled pair**. The trace formula and the absence of local bias for projective varying signs are essential. The proof does not optimize over arbitrary partially entangled states, address higher Schmidt rank or infer a particular physical noise process.
