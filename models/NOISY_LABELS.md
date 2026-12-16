# How often can the players' labels disagree?

Give the players one Bell pair and fair signs $s,r$ with correlation $t=1-2\Pr[s\ne r]$ in $[0,1]$. The signs are independent of the Bell state and the uniform questions. Each player sees only their own sign. Allow general local qubit measurements and independent private randomness, with no further shared randomness, communication or discarded trials. Require uniform probabilities for the four legal replies at each question, averaged over the local sign.

**Construction.** A strategy beats 8/9 precisely below 11/102 disagreement. **Converse draft.** Under these resource and marginal constraints the strategy is optimal for $t\ge40/51$, and no strategy beats 8/9 below that correlation. The converse is a hand argument pending independent review. The [tests](test_square_noise.py) check the construction and sample the signed-shift identity. This is a model threshold, unrelated to a hardware error-rate estimate.

## Retuning

Use the [cycle replies](square_recover.py) and flip the diagonal and the three cells $(i,i+1\bmod 3)$ when the local label is negative. Each line has one fixed cell, one diagonal cell and one other variable cell. The label randomizes the fixed cell and a fair measurement randomizes either variable cell independently of that label. Parity determines the third entry.

Let Alice's planar axes $A_i$ have angles $i\pi/3$, with $A_3=-A_0$. Bob measures along $tA_j+A_{j+1}$ normalized to unit length. Use the real XZ plane with the standard positive Bell state. The fixed cells contribute $3t$ to the sum $S$ of nine agreement correlations. Each column's other two cells contribute $R=\sqrt{1+t+t^2}$ by the dot product rule, including the closing minus sign. Thus

$$p=(9+S)/18=(3+t+R)/6.$$

Squaring $R>7/3-t$ gives $51t>40$. At 10.7% disagreement, leaving the axes at their $t=1$ values wins 88.879%, retuning wins 88.940%. Run `python3 -B models/square_noise.py` for the joint distributions summed over all questions.

## Bounding all strategies under the same constraints

Fix both response rules while varying the sign correlation. The label law gives $S_t=(1-t)S_0+tS_1$. At zero the labels are private and [the uniform bound](SOLO.md) gives $S_0\le3$. For $t\ge40/51$, $R\ge1+7t/10$ by squaring. If $S_1\le8.1$, interpolation already gives $S_t\le3+5.1t\le3t+3R$. Otherwise the total matched-label loss $9-S_1$ is below 0.9.

### Finding the cycle

Transpose Alice's effects in the Bell trace formula. For either label each legal answer $h$ has effect $p_h I+v_h\cdot\sigma$ with $\|v_h\|\le p_h$. Uniformity gives $p_h^++p_h^-=1/2$. Each sign observable has scalar part $s m_j$ for local sign $s$ and vector $u_{j,s}$ of norm at most $1-d_j$, where $d_j=|m_j|$. Any two biases sum to at most one since the two preferred signs coincide with probability at most 1/2 (they specify a triple). At a cell with biases $d,e$, matched loss is at least $d+e-2de\ge\min(d,1-d)$ by the scalar and vector bounds.

Suppose a line has all biases at most 1/2. Then $\sum d_j<0.9$ and $\sum d_j^2<0.45$. For each label, orthogonality of the constant and three sign columns on legal triples gives $\sum\|u_j\|^2=4\sum\|v_h\|^2\le4\sum p_h^2=1+\sum d_j^2$. Each cell correlation is at most $\max(d_j,\|u_j\|)$.

* Three vector maxima give at most $\sqrt{3(1.45)}<2.1$ in total.
* For one bias maximum $a$, the other vectors $u,v$ satisfy $\|u+v\|,\|u-v\|\le 1+a,1-a$ in some order. The sum and difference select the two groups where the other signs agree or disagree, each weighted twice. The parallelogram law gives $\|u\|^2+\|v\|^2\le1+a^2$. The line contributes at most $1/2+\sqrt{2.5}<2.1$.
* Two or more bias maxima give at most 2.

Each case costs over 0.9. Hence every line has exactly one bias above 1/2. A mismatch of their positions costs at least 1/2 at each of at least two cells. Opposite preferred signs at an aligned dominant cell cost at least one. The dominant cells therefore form an aligned permutation with matching signs. Relabel them as $(i,i+1)$, leaving a six-cycle.

### Keeping track of exceptions

Write $a_i,b_j$ for the row and column dominant deficits $1-d$. Put $D=\sum a_i+\sum b_j$, $P=\sum_{\rm dominant}a_i b_j$, $F=D-2P$ and $T=\sum_{\rm variable}d e$. Then

$$F+2T<0.9,\quad P\le F/2,\quad P+T\le D^2/4.$$

Indeed variable biases are at most their line deficit, and $d+e-2de\ge2de$ for them. Also $4ab\le a+b$ on dominant cells. The last estimate follows by multiplying the row and column deficit sums. Dominant cells contribute at most $3t-tF+(1-t)P$ by bounding each vector dot product by $ab$. Variable scalar terms contribute at most $tT$.

For each line split the effects by whether the preferred dominant sign is kept. The exceptional group has weight $a/2$ for either label (likewise $b/2$). Divide each group's signed vector sum by its weight, omitting zero weights. The resulting direction has norm at most one. The two variable slots use this direction up to signs whose product is the line parity times the group's dominant sign.

Sample these group choices independently per line, using the same choice for both possible labels. Bilinearity reproduces the variable vector terms on average. For each choice absorb a sign into each direction so the shifted slot has constant sign and the diagonal slot carries the local label times a constant. The product of the six edge constants is negative for evenly many exceptions, positive otherwise, since the six line parities multiply to minus one and matched preferred signs cancel. Vertex flips move all minus signs to the closing edge or cancel them.

Write each direction as $x+s y$ with $\|x\|^2+\|y\|^2\le1$. The diagonal averages have weights $(t,1)$ on mean and contrast dot products, the shifted ones $(1,t)$. For even exceptions use

$$\sum_{j=0}^2\|t x_j+x_{j+1}\|^2=R^2\sum_j\|x_j\|^2-t\|x_0-x_1+x_2\|^2,\qquad x_3=-x_0.$$

Swapping the coefficients preserves this identity. Cauchy on the stacked means and contrasts gives at most $3R$. For odd exceptions the triangle inequality gives $3(1+t)$. Odd parity requires at least one mismatched group on a dominant cell, of total union bound $(F+P)/2\le3F/4$. Since $3(1+t-R)\le0.9t$, the extra vector contribution is at most $0.675tF$.

Finally $T+(1-t)P/t\le T+11P/40\le5F/16$. For $F\ge2/3$ use $T\le(0.9-F)/2\le7F/40$ and $P\le F/2$. Otherwise maximize $(F+2P)^2/4-29P/40$ at the endpoints $0,F/2$ by convexity. Both $F^2/4$ and $F^2-29F/80$ are at most $5F/16$.

Adding the terms gives $S_t\le3t+3R-tF/80$ in the high matched-score case. At $40/51$ the overall cap is 7. Interpolating from $S_0\le3$ gives $S_t<7$ below that point. The exact optimum throughout the lower interval remains open here.

## Which opponent?

The 8/9 benchmark permits unlimited shared classical randomness. Under the same noisy-bit constraint and uniform replies, the [matched classical optimum](LABELS.md) is $1/2+t/6$. The Bell strategy beats that benchmark for every $t$ in the model.
