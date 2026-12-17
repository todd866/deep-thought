# Every finite window moves, but the infinite chain is rigid

Can a contradiction in a countable network of positive product intervals escape every finite test? **No**, for closed intervals with finite, strictly positive endpoints. But uniqueness can escape every finite test. The example below has only rational readings, two neighbours per site and at most one diagonal measurement per site.

## Why a contradiction has a finite witness

Suppose every finite subfamily of $L\le m_i m_j\le U$ fits, with $0<L\le U<\infty$. Work on one connected component in log coordinates. Each edge bounds the sum of its endpoint coordinates in a compact interval. On a bipartite component set one root coordinate to zero by adding a constant on one colour and subtracting it on the other. This preserves all sums. Otherwise a finite odd closed walk from the root bounds twice its coordinate by the alternating sum of edge intervals. A loop counts as odd.

In either case, a fixed finite path to each vertex gives compact bounds once those path edges are present. Fit increasing finite exhaustions, including the odd walk when needed. By successive subsequences and a diagonal limit all coordinates converge, since each is eventually bounded. Every constraint holds in the limit by closure. Components can be fitted separately. In particular the least uniform tolerance equals the supremum of the finite thresholds when that supremum is below one. It need not equal any one finite threshold.

## A locally finite example

Number the sites by the integers and put $r_j=1+1/(j+4)$ for positive $j$. Give every reading $p$ the same tolerance $e$, meaning $[(1-e)p,(1+e)p]$.

| Product | Reading |
|---|---:|
| $m_i m_{i+1}$, even $i$ | $3/16$ |
| $m_i m_{i+1}$, odd $i$ | $3/8$ |
| $m_{-2j}^2$ | $3/(8r_j^2)$ |
| $m_{2j}^2$ | $3r_j^2/16$ |

There is no diagonal reading at zero. Write $A=(1+e)/(2(1-e))$, $s=3(1-e)/8$ and $t_i=(m_i/\sqrt{s})^{(-1)^i}$. For $u_j=t_{2j}$ the adjacent constraints imply $u_{j+1}\ge u_j/A$. Indeed the even step has ratio in $[1/A,2]$ and the odd step in $[1,2A]$. The diagonal bounds are

$$1/r_j\le u_{-j}\le\sqrt{2A}/r_j,\qquad r_j/\sqrt2\le u_j\le\sqrt A\,r_j.$$

At $e=1/3$ we have $A=1$. The entire sequence $t_i$ is nondecreasing. The left lower bounds approach one and the right upper bounds approach one. Therefore every $t_i=1$ and **every mean is exactly $1/2$**. Every finite window nevertheless has a strictly feasible assignment at this tolerance. Tilt $t_i$ very slightly upward from one across the window, preserving all the strict diagonal margins and making both types of steps strictly increasing. Thus every finite window has full dimension. Its other solutions generally do not extend to the whole chain.

## The exact approach from below

In the window $[-2k,2k]$, the end bounds give $A^{-2k}/r_k\le\sqrt A\,r_k$, forcing $A\ge r_k^{-4/(4k+1)}$. Equality is attainable. Set

$$u_j=A^{-(j+k)}/r_k\quad(-k\le j\le k),\qquad t_{2j+1}=u_{j+1}.$$

Here $A>1/2$. The negative entries are at least $1/r_k$ and below one, while the positive entries exceed one and are at most $\sqrt A\,r_k$. The other diagonal limits hold because $r_j\le6/5$ and $A\ge(6/5)^{-4/5}> 18/25$. Every step is forced at equality, so this smaller window-specific threshold gives a single assignment.

For $\lambda_k=2r_k^{-4/(4k+1)}$ the exact window threshold is $e_k=(\lambda_k-1)/(\lambda_k+1)$. In particular $1/3-e_k\sim4/(9k^2)$ by expanding $\log r_k$. Thus the infinite threshold is approached strictly from below. At the common tolerance $1/3$ each window has $4k+1$ degrees of freedom even though their compatible infinite family is a point.

## The exact opening above the threshold

For $1/3\le e\le3/8$ define $B=\inf_{j\ge1} A^j r_j$. In a finite window restrict the infimum to $j\le k$. The central projection is exactly

$$\frac{1}{B}\le u_0\le \sqrt A\,B,\qquad
\frac{s}{B^2}\le m_0^2\le s A B^2.$$

Necessity follows by propagating each diagonal constraint to zero. For sufficiency set $u_{-j}=\min(1,A^j u_0)$ and $u_j=\max(1,u_0/A^j)$ for $j>0$. These obey the diagonal constraints by the definition of $B$ and the unused bounds straddling one. The successive even-site ratios lie in $[1/A,2]$, including at zero because $B\le A r_1$ and $A\le 11/10$. Choose each intervening odd entry equal to the next even entry.

For $A>1$ the first minimising index is the smallest positive $j$ satisfying $(j+5)^2\ge A/(A-1)$, by comparing successive terms. It grows like $1/\sqrt{A-1}$ as $A$ decreases to one. Consequently $\log B\sim2\sqrt{A-1}$ and the width of the central interval in $\log m_0$ is asymptotic to $6\sqrt{e-1/3}$. At every strictly larger tolerance a small uniform cube about the constant assignment fits, so arbitrarily many independent variations return.

[Exact calculator](square_chain.py) and [tests](test_square_chain.py) compare the finite thresholds and dimensions against the [general detector](SQUARE_FREEDOM.md). They also impose the two predicted central endpoints and nearby excluded values as extra rows. The countable argument and asymptotics are written proofs. This is a constraint network without any assumed dynamics or physical measure.

[A two-reading construction](SQUARE_ALPHABET.md) generates infinite rigidity by a reversible rotation. A shared grid for the logarithmic bounds rules out this type of hidden forcing.
