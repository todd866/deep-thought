# How soon can an adaptive record help?

Use the [feedback experiment](SQUARE_FEEDBACK.md) at one column and setting. The recorder and reader know the starting random choice, independent of the preparation. Each subsequent question is determined by that choice and the recorded bits. The budget is one **answer** bit per trial. The initial choice is side information. The criterion is expected Fisher information per trial relative to full answers, minimised across interior preparations and directions.

| Fresh trials | Best uniform fraction |
|---|---:|
| 1 | 1/4 |
| 2 | 5/16 |
| 3 | [0.341107937688…](SQUARE_THREE.md) |
| Any finite $n$ | Strictly below 2/5 |
| Limit | 2/5 |

## A rule with two possible states after initialisation

Choose a target uniformly from the four events $L+,L-,R+,R-$. Record whether it occurred. After a hit switch the target sign on the same coordinate. Otherwise keep it. The initial target must be known. Conditional on a particular start, this rule never observes the other coordinate. The guarantees average over the randomised design, so repeated independent blocks should redraw the start.

For a selected coordinate of magnitude $x$, let $p_t$ be the chance to target its rarer sign on trial $t$. Then $p_1=1/2$ and $p_{t+1}=p_t/2+(1+x)/4$. Its mean over $n$ trials is $(1+\beta_n x)/2$, with $\beta_n=1-2(1-2^{-n})/n$. By the conditional score identity the relative information matrix is diagonal. Each coordinate is chosen with probability one half, so weighting the two singleton values $2(1\pm x)/(3\pm x)$ gives

$$h_n(x)=\frac{3-x^2+2\beta_n x^2}{9-x^2}.$$

For two trials $\beta_2=1/4$ and the minimum in the limit $x\to1$ is $5/16$. For three trials $\beta_3=5/12$ and $h_3(x)=1/3+x^2/[6(9-x^2)]$.

For a stronger three-trial guarantee, use the switching rule with probability $27/28$. Otherwise choose one of the two mixed tests with equal probability and use it throughout. Their mean normalised matrix dominates $\operatorname{diag}(1-L^2,1-R^2)/2$ by replacing the two denominators $4-(L\pm R)^2$ with four in the positive outer products. Since $h_3(x)\ge1/3+x^2/54$, the mixture guarantees $19/56$ in every direction. [A sharper mixture and matching upper bound](SQUARE_THREE.md) give the exact three-trial optimum.

## Two-trial upper bound

Consider four limiting preparations. In preparation $z$ the mass of event $z$ tends to zero, its opposite sign has limiting mass $1/2$, and the other two events each have mass $1/4$. Only a binary test isolating $z$ retains any limiting fraction in the corresponding coordinate direction, and that fraction is one. It suffices to bound deterministic decision trees on events because revealing a random assignment at each possible history gives a mixture of these trees and can only improve information.

Average uniformly over the four preparations. The first test can isolate at most one event, giving average at most $1/4$. Let $q_z$ be the limiting probability of its yes answer. The second test on each branch can isolate at most one event. Its average payoff is at most $(\max q_z+1-\min q_z)/4$. Any two limiting laws differ in total variation by at most $1/2$, so this is at most $3/8$. Averaging the two trials gives $5/16$, attained above.

## Why the limit needs growing records

Here is a strict, generally loose bound for every finite horizon. Let $p$ denote the mixture weight of trees with at least one reachable singleton test. Trees without one have zero limiting rare-direction information, so a uniform fraction $f$ requires $f\le p$.

For each limiting preparation take the relative diagonal entry in its rare direction plus $3/2$ times the other entry. Each test scores at most one in this weighted sum by the [upper-bound calculation](SQUARE_FEEDBACK.md). Every tree counted by $p$ has a path to a first singleton test. Choose the preparation where the **opposite** sign to that target is rare. The singleton now scores zero in the weighted sum. Every preceding test on this path is nonsingleton, so each reachable branch has probability at least $1/4$ even at this limit. Hence that loss of one occurs with probability at least $4^{-(n-1)}$ in at least one of four preparations.

Average over preparations and trials. It follows that
$$\frac52 f\le1-\frac{p}{n4^n},\qquad f\le\frac1{5/2+1/(n4^n)}<\frac25.$$

This argument bounds each finite decision tree before averaging. Boundary values are interior limits of the normalised information, with finite histories and finitely many deterministic binary trees for fixed $n$.

[Implementation](square_short.py) and [tests](test_square_short.py) enumerate all 4,096 two-trial trees on events, differentiate the recorded path probabilities for horizons one through five at selected preparations, and check the three-trial matrix inequality on a rational grid. The general proofs above are written arguments.

[Counting the public starting labels](SQUARE_SEED.md) gives four distinct two-trial optima. Losing the label in the switching rule leaves an entire circle of indistinguishable preparations.

[Lean](SquareShort.lean) checks the spread of first-answer masses, the conditional arithmetic bound and its attaining choice, and the final strict inequality after clearing denominators. The statistical reduction is a written proof.
