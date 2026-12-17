# One batch of fresh trials suffices at quadratic cost

In the [independent trial model](SQUARE_SHOTS.md), the one-batch optimum is $Θ(n^2/δ^2)$ for simultaneous accuracy $δ≤π/384$ with probability at least $2/3$. The hidden-pair test gives the lower bound. The upper bound uses redundancy among the noisy scores. All measurements are specified before observing data. Only computation depends on the results.

## Allocation

Set $η=δ/10^8$. Collect one precise reference row against line zero and three independent complete tables for distances, signs and alignment. Use respectively
$$\lceil\log(200n)/(2η^2)\rceil,\qquad \lceil513\log(2)/(2η^2)\rceil$$
trials per reference entry and per entry of each complete table. The simultaneous reference error is at most $η$ except with probability $0.01$. Each other entry individually has error at most $η$ except with probability $p≤2^{-512}$ by the same exponential bound. Call these entries good. Diagonals are known. This costs $O(n^2/δ^2)$ since only one row uses a logarithmic multiplier.

Let $f$ be the [pair payoff](SQUARE_HARMONICS.md) and $L=7π/16$. On $[0,L]$ the derivative exceeds $1/128$. Clip estimates to the corresponding payoff range before inversion. Good observations of distances in that interval give error at most $128η$.

## Two overlapping groups

Use the precise reference row to include labels scoring at most $f(3π/8)$ in the near group and at least $f(5π/16)$ in the far group. On reference success, membership implies true reference distance at most $25π/64$ for near and at least $19π/64$ for far. Near-only and far-only labels have reference distances at most $21π/64$ and at least $23π/64$ respectively. These margins follow from monotonicity and $128η<π/64$. Thus far labels lift to a single interval of length at most $26π/64$ around the perpendicular. Near labels have known unsigned coordinates around line zero within $128η$.

To obtain unsigned coordinates in the far group of size $k>0$, choose a uniformly random member $b$ as origin, independently of all data. For $k<128$ use its distance row directly, with failure probability at most $127p$. For larger groups, except with probability at most $1/8$, at least $k/16$ members lie weakly on each side of $b$, by its rank in any fixed sorted order. For every member $i$ estimate $|x_i-x_b|$ by the $\lceil k/32\rceil$-th largest of
$$|\widehat d(i,j)-\widehat d(b,j)|,\qquad j\text{ in the far group}.$$
Here $x$ denotes true lifted positions. With probability at least $1-k2^k p^{k/128}$ every row has at most $k/128$ bad entries, by independence within rows and a union bound over subsets. At most $k/64$ comparisons per member are corrupted. The reverse triangle inequality bounds every good comparison above by the desired distance plus $256η$. At least $k/16$ witnesses lie on the side of $b$ opposite $i$, where the exact difference attains equality. Enough survive corruption to give the matching lower bound. This also handles ties. The empty group requires no work.

## Recover signs without a simultaneous bound on every edge

In each group sort by decreasing estimated radius. Give the first retained member positive sign, fixing the reflection convention. Discard radii at most $10000η$ by placing them at zero. For each other retained member let each preceding retained member vote for the sign predicting the closer score in the independent signs table. Use majority.

For true radii $0<B≤A≤L$ the two predictions differ by
$$f(A+B)-f(A-B)≥\frac{2\cos A\sin B}{16\sqrt2}>B/100.$$
This uses the square-root expression in the [complete-data proof](SQUARE_FULL_READOUT.md), with $A+B<π$. Both true radii exceed $9744η$. Each predicted value moves by at most $512η/16=32η$ from radius errors, by the global Lipschitz bound. Thus a good vote with a correct preceding sign is correct. Condition on the radii and their order. At the first sign error with $j$ predecessors at least $j/2$ fresh incident scores must be bad. The failure probability for both groups is at most $2\sum_{j≥1}2^jp^{j/2}$. The groups can share entries because this last step is a union bound. Up to a separate translation and reflection in each group all coordinate errors are now at most $E=10256η$. Within-group payoff errors are at most $2E/16$.

## Align only the missing pairs

The only remaining pairs join near-only to far-only members. Their true circular distances are at least $π/32$. Split near-only members by estimated sign. Each half and the far-only group has estimated coordinate span at most $L$ by the margins above. For each nonempty part use its estimated extreme labels as anchors. At most eight cross-anchor scores are needed from the independent alignment table, with failure probability at most $8p$.

For a point at estimated coordinate $u$ between endpoints $l,r$ of span $D>0$, the doubled unit vector is the linear combination of endpoint vectors with weights
$$\sin(2(r-u))/\sin(2D),\qquad \sin(2(u-l))/\sin(2D).$$
This follows by taking determinants against each endpoint. The weights are nonnegative and sum to at most $1/\cos D<6$. For zero span use one anchor. The relation holds after applying the group's unknown rigid orientation, so use products of these weights to interpolate cross dot products from the observed anchor dots.

In the true frame, estimated unit vectors differ from true ones by at most $2E$. Each anchor dot therefore differs from the corresponding estimated-vector dot by at most $64\sqrt2η+4E$ including observation error. The interpolated dot error relative to the true pair is at most $36(64\sqrt2η+4E)+4E$. Clip to $[-1,1]$. The payoff error is at most this bound divided by $32\sin(π/32)$ by rationalizing the inner square root at the true separation. It is less than $δ$. The sum of all failure probabilities above is below $1/3$.

The [decoder](square_one_batch.py) accepts precollected empirical means. Its proof constants are very large, so the practical planner retains direct averaging. [Tests](test_square_one_batch.py) exercise the geometry with synthetic bounded errors and sparse corruptions. They do not simulate the trial count or establish the probability theorem. This is a written proof.
