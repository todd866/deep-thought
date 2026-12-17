# How much tolerance removes the last contradiction?

The [interval detector](SQUARE_INTERVALS.md) tests positive product constraints. Here the input endpoints are positive rationals and the same relative tolerance $e\in[0,1)$ expands every interval to $[(1-e)L,(1+e)U]$. This includes any diagonal bounds. For $n\ge1$ labels the least feasible tolerance always has the form

$$e_*=\frac{Q^{1/k}-1}{Q^{1/k}+1},\qquad Q\ge1\text{ rational},\quad 1\le k\le n.$$

The algebraic degree bound $n$ is sharp. Both sides of the optimum have certificates checkable using only rational arithmetic.

## Reading a receipt

Pipe the [same JSON example](SQUARE_INTERVALS.md) into `python3 -B models/square_radius.py`. That input already includes 5% tolerance. It gives degree 4 and ratio 3258025/3111696 for the additional widening. Starting instead from the exact triangle readings gives degree 4 and ratio 25/16, so $Q^{1/k}=\sqrt5/2$. The degree field is the number of upper factors in a witness and need not be the minimal polynomial degree.

* The critical lists select upper and lower rows with the same label multiplicities. Each list has $k$ entries, including repeats. Their lower endpoint product divided by the upper endpoint product is $Q$. Cancellation forces $((1+e)/(1-e))^k\ge Q$. At the optimum every cited endpoint must be tight in every fitting assignment.
* For the other direction write $\lambda=(1+e)/(1-e)$ and $y_i=m_i/\sqrt{1-e}$. The constraints become $L\le y_i y_j\le\lambda U$. The receipt gives rational $s_i=y_i^{2k}>0$. Check $L^{2k}\le s_i s_j\le Q^2 U^{2k}$. Taking positive roots gives an assignment at exactly $e_*$. These squares belong to the powered system. They differ from the original squared means.
* For an already feasible system the ratio and degree are one, the critical lists are absent, and the squares directly certify feasibility.

[The verifier](square_radius.py) checks these conditions without calling the optimiser. The certificate is valid for the supplied intervals and uniform widening rule. It cannot decide which measurement caused a conflict.

## Finding a strongest witness

Compress two successive arcs of the [signed graph](SQUARE_INTERVALS.md) into one step. From $i$ through a common label $j$ to $h$, take the upper row $ij$ and lower row $jh$. Assign this step gain $L_{jh}/U_{ij}$. Indeed $y_h/y_i$ must be at least the gain divided by $\lambda$. Parallel steps can be replaced by the largest gain, retaining the row indices.

A closed walk of length $k$ with gain product $Q$ requires $\lambda^k\ge Q$. Conversely every contracting cycle in the signed graph alternates upper and lower arcs and yields such a violating walk. Thus the maximum cycle geometric mean, clipped below by one, is sufficient. Splitting a repeated-vertex walk into shorter closed walks shows that one constituent has at least the original geometric mean. A simple maximiser has at most $n$ steps.

For each start vertex the search retains the largest gain product reaching each endpoint at each exact length through $n$. It compares candidate roots by cross multiplication of exponents. The powered system then has rational endpoints $L^k,Q U^k$ and the original detector produces its assignment. This last step checks that the chosen obstruction really is strongest.

## A path that needs the full degree

Take $n$ labels in a path, with each adjacent product exactly one, a squared value of one at the first end and two at the last. For $n=1$ use both diagonal measurements on the same label. Removing any one row restores feasibility at zero tolerance, since each remaining path has at most one fixed end.

Walk from the last end around its diagonal, traverse the path, take the first diagonal and return along the path. This is an even walk of $2n$ edges. Start by assigning the last diagonal to the lower list and alternate sides. The product ratio is two, so $\lambda^n\ge2$.

At equality number the vertices by distance $j$ from the last end. Choose $y_j=\lambda^{b_j}$ where $b_{2r}=n/2-r$ and $b_{2r+1}=r+1-n/2$. Each adjacent sum is zero or one, the last squared value is two and the first is one or $\lambda$. This attains the bound.

The polynomial $X^n-2$ is irreducible over the rationals. A rational factorisation would give primitive integer factors by clearing denominators and removing contents. A product of primitive polynomials is primitive since reduction modulo any prime preserves a nonzero product. Modulo two the monic factors must then be positive powers of $X$, forcing both constant terms even, impossible for product $-2$. Since $e_*$ and $\lambda$ are invertible rational functions of one another, the tolerance itself has degree $n$.

[Tests](test_square_radius.py) check paths through nine labels, even cycles, disconnected graphs, altered certificates, the bridge and all 256 small interval squares. The degree theorem is a written proof.

[Geometry at the cutoff](SQUARE_FREEDOM.md) detects all forced endpoints and counts the remaining independent log-coordinate motions, including when several conflicts tie.
