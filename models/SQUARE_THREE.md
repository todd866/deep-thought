# The exact value of a three-bit adaptive record

Under the [short-record assumptions](SQUARE_SHORT.md), set

$$t=(39-\sqrt{1281})/8,\qquad v=\frac{72-4t}{24(9-t)}=0.341107937688\ldots$$

The best worst-direction fraction of full Fisher information over three trials is **exactly $v$**. This is a randomised design with an independent starting choice known to the reader. Only one answer bit is retained per trial. The minimum occurs at an interior preparation. The one- and two-trial upper bounds used limits where an event becomes rare.

## The two rules

Number the events $L+,L-,R+,R-$ from 0 through 3. Tests 0 through 3 ask whether that event occurred. Test 4 asks about membership in $\{0,2\}$ and test 5 about $\{0,3\}$. A tree lists the root followed by its yes subtree and then its no subtree.

* A uses 3232323, the sign switch after a hit.
* B uses 5252353. Start with test 5. On yes ask 2, then ask 5 after a hit and 2 after a miss. On no ask 3, then ask 5 after a hit and 3 after a miss.

Choose B with probability $\lambda=36/[(39-8t)(9-t)]$, about 11.70%, and A otherwise. Independently relabel the events uniformly by exchanging coordinates and flipping either sign, giving eight symmetries. Retain this choice as part of the known design. The information is averaged over this choice. A single fixed relabelling has no such guarantee.

## Lower bound for all preparations

Use the [normalised matrices](SQUARE_FEEDBACK.md). Write $z$ for the signed overlap associated with an event, in order $L,-L,R,-R$. Expected test counts divided by three are

| Rule | Each singleton | Each mixed test with $s=L+R,L-R$ respectively |
|---|---:|---:|
| A | $(12-5z)/48$ | 0 |
| B | $(14+z^2-9z)/96$ | $(20-s^2)/96$ |

Sum the path probabilities to each node and average over the eight relabellings. These are degree at most two in each variable. The [exact interpolation check](test_square_three.py) verifies the table on the nine points $\{-1,0,1\}^2$, which determine all the coefficients. Only the path probabilities are evaluated on the boundary.

For a diagonal entry write $q=L^2$ or $R^2$. A is diagonal with entry $A(q)=(72-4q)/[24(9-q)]$. For B the singleton contribution is $(42+7q-q^2)/[24(9-q)]$. Each mixed outer product has coefficient $2(20-s^2)/[96(4-s^2)]\ge10/96$. Replace both by this lower bound in positive semidefinite order. The off-diagonal terms cancel and the contribution is at least $5(1-q)/24$. Hence B dominates a diagonal matrix with entries $B(q)=(87-43q+4q^2)/[24(9-q)]$.

Since $4t^2-39t+15=0$, the two functions agree at $t$. Direct subtraction gives

$$(1-\lambda)A(q)+\lambda B(q)-v=\frac{4\lambda(q-t)^2}{24(9-q)}\ge0.$$

Thus every direction retains at least $v$. At $L=R=\sqrt t$ the difference direction attains equality. The mixed sum test is perpendicular to it and the mixed difference test has $s=0$.

## Matching upper certificate

Average over four equally weighted states $(L,R)=(l x,r x)$ with $l,r\in\{-1,1\}$ and $x=\sqrt t$. In each state evaluate the normalised information in the unit direction $(l,-r)/\sqrt2$. A uniform guarantee cannot exceed this average.

Multiply each directional reward by $9-t$. For a singleton with signed overlap $h x$, the scaled reward is $3-t-2h x$. For a mixed test it is $(9-t)(1-t)$ when the two selected signs cancel at the state and zero otherwise. These are the six choices in the certificate. A constant or whole-coordinate question gives zero information and state-independent branching, so can be replaced by an informative question followed by the better continuation regardless of the answer. Revealing independent randomness reduces any channel to a mixture of deterministic trees as in the [fixed schedule proof](SQUARE_FLOOR.md).

For a history $H$ let $P_s(H)$ be its probability at state $s$, including only the probabilities of the answers to the specified tests. With $V(H)=0$ after three trials, compute

$$V(H)=\max_j\left\{\sum_s P_s(H)\,g_s(j)+V(H,j,1)+V(H,j,0)\right\},$$

where $g$ denotes the scaled reward. This recurrence sums expected conditional information. It optimises both possible continuations independently for every root. The [executable certificate](square_three.py) gives $V(\varnothing)=36-2t$. Dividing by four states, three trials and $9-t$ gives exactly $v$.

The computation uses rational coefficients. The sum over signed states cancels odd powers of $x$. Reduce $t^2$ to $(39t-15)/4$ and compare $a+bt$ by checking signs before squaring against $1281b^2$. Both listed trees attain the upper average. This is a written argument with an exact Python certificate. It concerns the specified precision criterion and makes no claim about optimal quantum play.
