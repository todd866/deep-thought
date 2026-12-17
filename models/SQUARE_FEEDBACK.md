# Feedback raises the uniform information guarantee from 25% to 40%

Use the [four events and precision criterion](SQUARE_FLOOR.md) at one column and phase setting. Each new trial uses a fresh preparation with the same unknown overlaps $L,R$. Record one answer bit per trial. Allow the recorder to choose its next binary comparison using only earlier **recorded** bits and known labels. The reader can reconstruct every comparison. There is no extra message between players or hidden history of discarded answers.

The best uniform fraction of full Fisher information approaches **2/5** as the trial count grows. No finite horizon can exceed that uniform guarantee. A predetermined schedule has maximum floor 1/4. This concerns expected Fisher information of the recorded transcript, with both real overlaps free in the interior. It gives no finite-sample estimator guarantee.

## Normalisation and an upper bound

Divide information matrices on both sides by the square root of the full information matrix, meaning $J=I_{\rm full}^{-1/2} I_{\rm bit} I_{\rm full}^{-1/2}$. Full information in coordinates $L,R$ has diagonal $1/[2(1-L^2)],1/[2(1-R^2)]$. Up to complement, a deterministic binary question about the four events is constant, selects one event, selects a whole coordinate pair, or selects one sign from each pair.

* A rare singleton for a coordinate of magnitude $x$ gives only that diagonal entry $a(x)=2(1+x)/(3+x)$. Its opposite gives $a(-x)$.
* A whole pair has probability one half throughout and gives no information.
* For the two mixed tests with binary sign means $(L+R)/2$ and $(R-L)/2$, write $u=\sqrt{1-L^2}$ and $v=\sqrt{1-R^2}$. The matrices are $2(u,\pm v)^T(u,\pm v)/(4-(L\pm R)^2)$ with matching signs.

These follow by differentiating the Bernoulli probabilities. Random channels are bounded by revealing an independent draw of the deterministic assignment as in the predetermined proof.

Take $R=0$ and $L$ tending to one. For every deterministic question the limiting value of $J_{11}+3J_{22}/2$ is at most one. A rare left event gives one, a right singleton gives one, and either mixed test gives one. This bound is uniform up to a vanishing error because the list is finite. For feedback, the log likelihood is a sum of conditional log probabilities. Each conditional score has mean zero given the past, so cross terms vanish. Total information is the sum of expected conditional information matrices. Therefore the same bound holds per trial even when the question weights depend on the true preparation through the transcript. A uniform fraction $f$ requires $(1+3/2)f\le1$.

## A design for known overlaps

Let $x=\max(|L|,|R|)$ and $y=\min(|L|,|R|)$. Normalise the following weights to sum to one.

1. If $y(1+3x)>1-x$, ask the two rare singleton questions with weights $1/a(x),1/a(y)$. This gives a scalar matrix with reciprocal scalar $1+1/(1+x)+1/(1+y)\le5/2$.
2. Otherwise use both mixed tests with respective weights $(4-(L\pm R)^2)/4$, and the rare singleton of the larger coordinate with weight $(x^2-y^2)/a(x)$. The mixed cross terms cancel. Before normalising, both diagonal entries equal $1-y^2$. The reciprocal scalar after normalising is
$$2+\frac{x(x+y^2)}{(1+x)(1-y^2)}.$$
This is at most $5/2$ because $(1+3x)y^2\le(1-x)(1+2x)$ follows from the branch condition and $0\le y\le1$.

For example, using the second rule alone fails at $L=-11/12,R=-7/12$, giving $2185/6361$. The singleton rule covers this region. The branch test gives a sufficient guarantee and need not maximise precision at each individual state.

## Learning the design without extra records

In $N$ trials use $n=\lfloor\sqrt N\rfloor$ pilots for each mixed test, for $N$ large enough to leave trials over. Subtract and add the two empirical sign means to estimate $L,R$, clipping to the closed square. Each estimate before clipping is unbiased with variance at most $2/n$. The probability that either clipped error exceeds $\delta$ is at most $4/(n\delta^2)$ uniformly. Apply the design to these estimates and round the remaining test counts by largest remainders. Each frequency error is at most $1/(N-2n)$.

Why is this uniform even near a rare event? For each chosen test compare its normalised information at the estimate and at the truth, keeping the chosen question fixed. Singleton entries are continuous on the whole closed square using the signed expression $a(\pm L)$ or $a(\pm R)$. Mixed tests are selected only when the smaller estimated magnitude is at most $1/3$, since $y\le x$ and $y(1+3x)\le1-x$. Thus for errors below $1/6$ the smaller true magnitude is at most $1/2$. On that compact set both mixed denominators stay positive. The finitely many relevant matrices are uniformly continuous there. Endpoint formulas at estimated boundary points are interpreted by limits. The comparison never requires continuity of the branch decision.

Take $\delta=n^{-1/4}$. With probability tending uniformly to one, the chosen mixture at the truth differs from its value at the estimate by vanishing operator norm. Rounding loses at most $6/(N-2n)$ in that norm because each test is bounded by full information. Bad pilot histories and the pilot trials themselves contribute positive semidefinite information and can be dropped for a lower bound. Their respective probability and fraction vanish. The conditional score identity then gives a uniform asymptotic floor of at least $2/5$.

[Policy](square_feedback.py) uses only counts of pilot ones. [Exact tests](test_square_feedback.py) check signed interior points against direct event probabilities, all binary codes near the upper-bound witness, and the rounded schedule. The uniform limit is a written proof.

[Short records](SQUARE_SHORT.md) already give a sharp 5/16 guarantee at two trials. No finite horizon reaches the asymptotic limit.
