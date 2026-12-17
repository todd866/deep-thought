# Which labeled pairs recover the phase record?

Use the [uniform common-plane payoff](SQUARE_HARMONICS.md) at the equally spaced lock $q_i=iπ/n$ for $n≥3$. At each tick observe the exact expected payoffs of a fixed set of labeled pairs, together with the uniform mean over all distinct pairs. Write $x$ for the mean-zero phase deviation with $‖x‖_∞≤π/(8n)$. This is a local result for the model's optimized payoff, with fixed labels and exact probabilities.

**Criterion.** Delete measured edges with $2|j-i|=n$ (perpendicular lines). The remaining graph is connected if and only if these observations determine every such $x$. In particular $n-1$ carefully chosen pairs suffice, and fewer never suffice. For the [reversible phase model](SQUARE_DECODE.md), the same criterion determines whether every complete history in this neighborhood identifies the state, even given its total squared amplitude.

## Recovering the state

For $i<j$ put $d=(j-i)π/n$. The payoff is
$$ f(t)=1/2+(\sqrt2/8)(1+\cos((t-π/2)/2)),\qquad t=d+x_j-x_i. $$
A retained edge has $|d-π/2|≥π/(2n)$ and $|t-d|≤π/(4n)$. Thus $t$ stays in $(0,π)$ on a known side of the maximum. Invert that branch, subtract $d$, integrate the differences along a spanning tree and remove the mean. The path of consecutive labels always works. The exact two-sided phase record then reconstructs the state by the decoder theorem.

For two admissible vectors whose tree scores differ by at most $ε$ per edge, the mean value theorem bounds each difference error by $ε/m$, where
$$m=(\sqrt2/16)\sin(π/(8n))≤|f'(t)|.$$
Along a tree of diameter $D$ the error vector therefore has range at most $Dε/m$. Its mean is zero, so the same bound controls its maximum absolute entry. A star from label zero with its missing perpendicular neighbor attached to label one when needed gives $D≤3$. This estimate concerns phase error between admissible solutions. No uniform recovery of an infinite energy budget from per-tick noise is implied.

**Uniform stability with the minimum number of pairs.** Choose hubs $0,h=⌊n/2⌋$. Connect them through $⌊h/2⌋$ (directly for $n=3$) and attach each remaining line to its nearer hub in cyclic distance. The diameter is at most four. The connecting steps have length at most $⌈h/2⌉$, and all other steps have length at most $⌊⌈n/2⌉/2⌋$. For $n≥6$ both bounds are at most $(n+2)/4≤n/3$. For $3≤n≤5$ all steps have length one. The unperturbed angular distance from the payoff maximum is thus at least $π/6$. After perturbation it is at least $π/12$. Consequently the phase error is at most
$$\frac{64}{\sqrt2\sin(π/24)}ε$$
for every $n$. The admissible neighborhood still shrinks with $n$ to preserve the ordering of the lines.

## Why even the global mean fails across a cut

Take any nonempty proper union $S$ of connected components of the retained graph. Let $b_i$ be its indicator and $v_i=b_i-|S|/n$. Compare $av$ and $-av$ for $0<a≤π/(8n)$. Every retained edge has zero deviation difference. Every deleted edge has equal payoffs by symmetry about $π/2$.

For each cyclic offset $k=1,…,n-1$, the differences $b_{i+k}-b_i$ with indices modulo $n$ lie in $\{-1,0,1\}$ and sum to zero by permutation. Hence the numbers of positive and negative differences agree. Both preparations give the same multiset of perturbed separations modulo $π$ at that offset. Pooling offsets counts every unordered edge twice with equal payoffs in both orientations. Even the complete unlabeled payoff histogram agrees. Any retained-type edge across the cut would distinguish the signs.

## Keeping the budget fixed

At ticks $4k+1,4k+3$ for $k≥0$ put the two pulses $a_kv,-a_kv$ in either order independently. Use zero elsewhere and positive square-summable amplitudes within the bound. Every observation above agrees for all choices. At time zero the past queue and visible deviation vanish. Each four-step block contributes the squared incoming norms decoded from exactly the same four ordered pairs
$$ (0,a_kv), (a_kv,0), (0,-a_kv), (-a_kv,0) $$
in some order. Thus total squared amplitude is identical without assuming an odd response. Decoding realizes all choices. The square-summable tails make the map from binary sequences continuous, and the phase histories distinguish all choices. Compactness gives a Cantor set of distinct states in one observation fibre.

The [implementation](square_readout.py) assumes consistent exact local data and uses a breadth-first tree. The [tests](test_square_readout.py) cover reconstruction through 32 lines, all nontrivial cuts up to complement for 3 through 9 lines, and swapped pulse replay. This is a written proof with numerical checks.

## What Lean checks

[SquareReadout.lean](SquareReadout.lean) proves the histogram identity for any permutation of a finite set. For a cyclic offset use the permutation adding that offset modulo $n$. For each bin use the score obtained by perturbing the offset by $a(b_j-b_i)$ and then binning the payoff. Swapping the two Boolean inputs negates the perturbation. The histogram theorem needs the same scoring function at every vertex of the permutation. It permits a different function at each offset.

The theorem `detects_iff` proves that measured tests distinguish all nonconstant binary cuts from their reversals exactly when every nontrivial cut crosses a measured edge sensitive to orientation. Adding all the permutation histograms above leaves that criterion unchanged. The theorem `relative` recovers agreement up to a common translation from equal edge differences under this cut condition. The [phase proof](SquarePhaseReadout.lean) verifies the exact collision law on $[0,π]$, orientation sensitivity for opposite nonzero perturbations within that interval, local injectivity, and centered reconstruction under the cut and branch conditions. It also verifies the branch bounds below. The tree geometry, derivative estimate and infinite-history construction remain written arguments.

## A fixed radius when labels follow the lines

For $n≥16$, a different tree recovers every centered vector with $‖x‖_∞≤π/32$, independent of population size. Labels must follow the original oscillators. This is an instantaneous measurement theorem. Unmeasured neighbors may cross, so it does not extend any dynamics that require preservation of rank.

In units of one period $π$, round $0,1/4,1/2,3/4$ to the nearest grid points, breaking ties upward. Connect the four distinct hubs in that order as a path. For each remaining point find the nearest **ideal** quarter and join the point to the rounded hub one quarter ahead, cyclically. Each hub rounding costs at most $1/(2n)≤1/32$. Thus a leaf edge has forward length between $1/4-1/8-1/32=3/32$ and $1/4+1/8+1/32=13/32$ modulo one. Hub edges differ from $1/4$ by at most $2/32$. The tree has $n-1$ edges and diameter at most five.

With labels ordered by initial index, each measured separation starts in $[3,13]π/32$ or $[19,29]π/32$. Its change is at most $2π/32$. It stays inside $(0,π)$ and at least $π/32$ away from the maximum. The previous derivative argument now bounds the maximum phase error by $80ε/(\sqrt2\sin(π/64))$ uniformly in $n$. This concerns errors between two admissible phase vectors. The test uses alternating deviations at the radius limit, including order reversals for $n>16$, through a sample of 4097 lines.

The [sharp tree radius](SQUARE_TREE_RADIUS.md) extends this fixed-label result to every population size from three onward and separates the maximum radius from uniform noise stability. That extension uses only the labeled scores.
