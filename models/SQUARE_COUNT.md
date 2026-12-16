# Counting all holes at radius two

Fix the earlier messages in a [product game](SQUARE_PRODUCT.md). Use Hamming distance on the vulnerable rows and include every simplex of diameter at most two. Let $s,p,d$ count the square, path and disconnected blocks, respectively, and let $m=s+p+d$. For $m>0$ define $C_j$ by

$$\sum_j C_j z^j=(2+z)^{2s}(4+3z)^p(4+2z)^d.$$

The ordinary Betti numbers over the two-element field are

$$\beta_0=1,\qquad \beta_1=d\,4^{m-1}-2^d+1,\qquad \beta_2=0,$$
$$\beta_3=C_3+C_4-C_5+C_6-\cdots,\qquad \beta_i=0\quad(i>3).$$

For example, three disconnected blocks have 41 independent loops and eight independent three-dimensional classes. Three path blocks have no independent loops and 27 three-dimensional classes. The message law and expected game loss agree.

## An independent check from the literature

The pure square case is a binary hypercube. [Adamaszek and Adams](https://arxiv.org/abs/2103.01040) determine its homotopy type at scale two. The [hypercube lower bounds paper](https://link.springer.com/article/10.1007/s40840-024-01663-x) explicitly notes that eight three-dimensional faces cannot account for all nine classes of the four-cube. Our [replay](test_square_count.py) takes the eight face cycles and adds the eight even-parity vertices as a ninth sphere. Among these vertices only complements fail to be adjacent, so their induced complex is the boundary of a four-dimensional cross-polytope. Elimination modulo the full boundary space gives ranks eight and nine. No priority claim is made.

## Reduction to cubes and extra edges

Split each square into two binary coordinates. In every resulting factor the unit-distance graph is a forest. Distances between distinct vertices are one on forest edges and two otherwise. Distances add across factors. Let $X$ be the ordinary cubical product of these forests. Its $j$-cube count is $C_j$ and its $2^d$ components are contractible. A cubical square uses two distinct factors. Its four vertices span a tetrahedron in the Rips complex.

The following reduction explains why a high-dimensional flag complex has such a short chain calculation.

1. **List the cliques.** Every clique lies in a single factor slice, a closed unit ball, a cubical square, or a parity tetrahedron of a three-cube. To check this, a clique outside a single slice contains a diagonal pair differing by a unit step in each of two factors. Write that pair as 00 and 11 with the other coordinates suppressed. The two intermediate corners are 01 and 10. Every other common radius-two neighbor belongs to the closed unit ball of one of those corners. A change in a third factor requires an intermediate corner in the first two positions. Within the first two factors, a point sharing neither coordinate with either endpoint would have to neighbor both ends of a forest edge, which is impossible. A point sharing one coordinate must be within one step of the opposite endpoint in the other coordinate, unless it is itself a corner.
2. **Check the overlap.** Outside the square, take one neighbor of each intermediate corner. They can be within distance two of each other only by taking the identical step in a third factor. Indeed two outward steps in the same original factor would require a triangle or four-cycle there, and outward steps in different original factors cost two in each. One outward step and one third-factor step cost at least three. The matching third-factor steps give precisely a parity tetrahedron, with no room for a fifth vertex. Each three-cube has two such tetrahedra.
3. **Remove the parity interiors temporarily.** Leave their triangular boundaries. In a closed unit ball with center $v$, pair each set of at least three neighbors using at least two factors with that set plus $v$. Collapse in descending order of set size. Such a set belongs to only one unit ball since two distinct unit balls intersect in at most two vertices in a product of forests. It lies in no single slice or square, since a square has at most two neighbors of a given center. Hence each indicated face is free when processed.
4. **Simplify the remaining pieces.** The remaining complex consists of the single-factor simplices and the square tetrahedra. Each square tetrahedron retracts relative to its perimeter onto a square disk triangulated along one diagonal. Its interior and diagonals belong to no other remaining piece. Each factor simplex retracts relative to its unit forest onto a spanning tree containing that forest. This uses one additional edge per disconnected slice. The result is the two-skeleton of $X$ with $d\,4^{m-1}$ extra edges. These edges connect the components, yielding the displayed $\beta_1$. The square two-skeleton already has the same first homology as $X$.
5. **Reattach the parity cells.** A triangle of three same-parity corners lies in the unit ball of the opposite-parity corner adjacent to all three. Coning to this center replaces it by three triangles on square faces, homologously in the complex with parity interiors removed. Applying this to all four triangles covers each of the six square faces by two half-squares, one on each side of a diagonal. Thus each parity cell attaches along the cubical boundary of its three-cube. Both parity cells have the same boundary over the two-element field.

Consequently the reduced third boundary matrix is the cubical third boundary with each column repeated twice. The extra edges are absent from every square boundary. Since $X$ has zero positive-dimensional homology, the repeated columns kill the full second homology and their rank is $C_3-C_4+C_5-\cdots$. Subtracting that rank from $2C_3$ proves the formula. The reduction leaves no higher cells.

## Checks and scope

The [counter](square_count.py) computes the polynomial and separately generates simplices from distances and eliminates their boundaries. [Tests](test_square_count.py) compare ranks through degree three on all 20 unordered products with zero through three blocks and on four disconnected blocks with 256 vertices. The empty product is a point. Four disconnected blocks have 256 extra edges joining 16 original components, hence 241 independent loops. The general reduction is a written argument, separate from these finite checks. It assumes the specific product metric, not an arbitrary strategy with the same score.

[Persistence across scales](SQUARE_SCALE.md) distinguishes the eight degree-three classes that vanish from the twelve that appear when three disconnected blocks pass from radius two to three.
