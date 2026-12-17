# How much does a partial copy cost?

Two readers can both guess a fair bit correctly 75% of the time. One knows the answer on half the runs and guesses blindly otherwise. The other gets a noisy hint of the same quality every time. Ask each to leave a separate record that lets a stranger guess correctly 65% of the time. Under the controlled write below their best possible recovery scores differ.

| Reader | Best echo with this record | Best echo if all guessing power is exported |
|---|---:|---:|
| Sometimes certain | 44/45 | 8/9 |
| Always noisy | 43/45 | 7/9 |

Both start at 7/9 after the initial write and recover 9/9 if they export nothing. The distinction is experimentally relevant only with control over the export policy.

## What the reader can do

Use [the correlated target model](SQUARE_READERS.md). The reader sees a classical view consisting of fixed side information and a masked bit. Changing the input swaps two possible views. Label each pair by $j$, with weight $w_j$ given by its total probability for input zero. Discard zero-weight pairs. Order the views so their conditional probabilities given this pair are $(1+a_j)/2,(1-a_j)/2$ for input zero, reversed for input one. Thus $0≤a_j≤1$. The original guessing advantage is $d=\sum_j w_j a_j$.

While the view is available, let it coherently control preparation of a unit vector $u_j$ or $v_j$ in a clean output, preserving the view and resetting all workspace. Then undo the target flips. A stranger gets only the retained output. No side information travels separately. We optimise the original fixed magic-square strategy's echo score over these exports.

Write $V=(9p_{echo}-7)/2$ and $D$ for twice the stranger's best success probability minus one. For any price $t≥0$ the exact optimum is

$$\max (V+tD)=\sum_j w_j\sqrt{1+t^2a_j^2}.$$

To see this, put $s_j=\sqrt{1-|⟨u_j,v_j⟩|^2}$. The [one-bit score](SQUARE.md) gives $V=\sum_j w_j Re⟨u_j,v_j⟩$. The difference of the stranger's two density matrices is the sum of $w_j a_j (|u_j⟩⟨u_j|-|v_j⟩⟨v_j|)$. Each unweighted projector difference has nonzero eigenvalues $±s_j$ when $s_j>0$, since its trace is zero and the trace of its square is $2s_j^2$. Maximising the difference of acceptance probabilities over binary measurements gives $D≤\sum_j w_j a_j s_j$. Apply Cauchy–Schwarz to each pair $(\sqrt{1-s_j^2},s_j)$ against $(1,t a_j)$. This uses the same two-branch geometry as [Englert's visibility inequality](https://doi.org/10.1103/PhysRevLett.77.2154).

One output qubit attains all the terms together. Use real amplitudes $u_j=(\sqrt{(1+s_j)/2},\sqrt{(1-s_j)/2})$ and swap them for $v_j$. The projector differences are all $s_j Z$, so measuring in one common basis is optimal. Set $s_j=t a_j/\sqrt{1+t^2a_j^2}$. As $t$ increases, $D$ runs continuously from zero to $d$ in the limit. For full export set $s_j=1$ on positive biases and zero otherwise. Then $V$ is exactly the total weight of zero biases. If $d=0$, the only possible $D$ is zero.

## Sharp bounds when only the average is known

For $0<d≤1$ and $0≤D≤d$, the best visibility at that exported advantage satisfies

$$\sqrt{1-(D/d)^2}≤V_{best}(D)≤1-d+\sqrt{d^2-D^2}.$$

The common choice $s_j=D/d$ attains the lower guarantee. A single bias $a=d$ forces it to be optimal. For the upper bound use $1-V≥\sum_j w_j a_j(1-\sqrt{1-s_j^2})$ and Jensen's inequality with weights $w_j a_j/d$. Biases zero and one with mean $d$ attain the upper bound by acting only on the certain runs. At $d=1/2,D=3/10$ this gives the table. The earlier linear score for a [retained copy](SQUARE_READERS.md) is the full-export endpoint of the sometimes-certain model.

## What the whole curve identifies

For finite views the exact optimum as a function of price determines the distribution of $a_j$, up to merging equal biases. Expand near zero. The coefficient of $t^{2k}$ is the nonzero binomial coefficient $\binom{1/2}{k}$ times the weighted moment of $a_j^{2k}$. For two proposed finite distributions, interpolate each point indicator by a polynomial on the union of their squared supports. Equality of all moments forces equality of each mass. If each has at most $m$ distinct biases, moments through order $2m-1$ of the squared bias suffice. This is an identifiability statement for exact optima. A measured suboptimal policy or noisy derivative estimates need not identify the distribution.

[Exact checks](test_square_export.py) use rational amplitudes and projector differences, compare competing policies and check the two endpoints.

[Encoding for a whole audience](SQUARE_AUDIENCE.md) preserves this optimum for every monotone pattern of group advantages with the same maximum.
