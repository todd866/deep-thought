# The largest unambiguous radius for a tree

Fix $n≥3$ labeled lines initially at $q_i=iπ/n$. Measure exactly $n-1$ fixed labeled [pair payoffs](SQUARE_READOUT.md) at one instant, with no additional score or histogram. Reduce each separation modulo $π$ before evaluating the payoff. Use real, mean-zero deviations $x$ with $‖x‖_∞≤r$. Labels follow oscillators across crossings.

**The sharp radius common to all population sizes is $π/16$.** A tree with a population-independent inverse error bound attains it. Optimizing the radius separately for each size instead approaches $π/8$ and forces at least linear growth of the inverse error constant.

## Exact threshold

For $r>0$ a disconnected graph fails because a small shift constant on components can preserve the mean and every measured difference. Thus injectivity requires a tree. For each tree edge $ij$ let $δ_{ij}$ be the distance of $q_j-q_i$ to the nearest multiple of $π/2$. The exact largest radius is
$$ R(T)=\tfrac12\min_{ij∈T}δ_{ij}. $$

Indeed the periodic payoff is strictly monotone between consecutive folds, including both endpoints. At radius at most $R(T)$ every measured difference stays on its original branch. Integrate recovered differences on the tree and subtract their mean. Radius zero is trivial.

Conversely take an edge attaining the minimum and a signed correction $c$ to its nearest fold. Put $x_i=-c/2,x_j=c/2$ and all other entries zero. Removing that edge gives two components. Let $b$ be the indicator of one component minus its mean. For $r>R(T)$ take $0<t<r-R(T)$. Both $x±tb$ belong to the centered ball and are distinct. Only the removed edge sees a changed difference. Its two angles reflect about the fold, yielding identical scores by cosine symmetry at $π/2$ and periodic reflection at zero. This witness need not preserve an extra global payoff.

## Optimal radius for each population

For cyclic step $1≤k≤⌊n/2⌋$, clearance in grid units is $n/4-|k-n/4|$. The largest radius is
$$R_n=\frac{π}{2n}(n/4-e_n),\qquad
e_n=\begin{cases}
0 & n=4,\\
1/4 & n\text{ odd},\\
1/2 & n≡2\pmod 4,\\
1 & 4\mid n,\ n≥8.
\end{cases}$$
Allowed steps connect the labels exactly when their gcd together with $n$ is one, since walks give integer combinations modulo $n$. For odd $n$ the nearest integer to $n/4$ is coprime to $n$ because four times it differs from $n$ by one. For $n=4m+2$ use the tied steps $m,m+1$. For $n=4m$ step $m$ alone suffices only when $m=1$, otherwise adding $m-1$ suffices. The smallest $R_n$ occurs at $n=8$.

## Uniform stability at the common radius

For $3≤n≤8$ use consecutive labels. For $n≥9$ put $L=⌈n/8⌉$, $w=⌊n/3⌋-L$. From each block start $s=0,w,2w,…<n-1$ reach the next $w$ labels (up to $n-1$) via the hub $s-L$ modulo $n$. Attach each vertex only on first visit. Every start was reached by the previous block and every edge has cyclic length in $[n/8,n/3]$. Since $w≥n/16$ (directly for 9 through 13, then by $w≥5n/24-2$), at most 16 blocks suffice. Root depth is at most 32, hence diameter at most 64.

At $r=π/16$ the measured separations stay at least $π/24$ from the smooth maximum. They can touch the cusp at zero but stay on a known side. On each closed branch the slope magnitude in the interior is at least $m=(\sqrt2/16)\sin(π/48)$. Hence two admissible states differing by at most $ε$ per observed payoff differ by at most $64ε/m$ in maximum phase norm. This is a deterministic bound between admissible states, without a sampling model.

## Why optimizing radius costs stability

In any radius-optimal tree every signed step lies within one grid unit of a multiple of $n/4$. Reaching label $⌊n/8⌋$ from zero takes at least $⌊n/8⌋$ steps by adding the errors along the path. Take graph distance from zero, subtract its mean and scale by a sufficiently small positive $t$. This centered perturbation has norm at least $t⌊n/8⌋/2$, yet every observed separation changes by at most $t$. The payoff is globally $\sqrt2/16$-Lipschitz by periodic continuity and the derivative bound. Relative to the zero state any inverse Lipschitz constant is therefore at least $8⌊n/8⌋/\sqrt2$, even locally. This argument also applies away from the maximal radius when the same tree is retained.

[Lean](SquareTreeRadius.lean) verifies closed-branch uniqueness, reflection about the maximum and the abstract cut collision given symmetry on crossing edges. The periodic extension, combinatorics and quantitative estimates above are written proofs. The [constructor](square_readout.py) implements both choices. The [tests](test_square_readout.py) compare against a gcd search through 300 lines and exhibit the eight-line collision.

With [adaptive or complete labeled observations](SQUARE_FULL_READOUT.md), the common closed radius doubles to π/8. The residual ambiguity is a global reflection.
