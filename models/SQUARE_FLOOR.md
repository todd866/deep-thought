# A bit that works across unknown preparations

The [middle-sign bit](SQUARE_BIT.md) recovers every overlap in the two-setting scan. At a complete copy it retains half of full Fisher information in every direction. Yet the retained fraction can approach zero for a partially coherent preparation. Here is the best uniform guarantee when the recorder must choose its schedule before learning the state.

Fix one column and phase setting. Keep the trial index, row, column and setting. Each trial has a fresh preparation. Allow any predetermined mixture of single-trial codes with the code index known. No state-dependent choice, extra answer-dependent labels or joint processing across trials is allowed. Compare the information per informative trial in the real overlap coordinates $L,R$ with $|L|,|R|<1$. Both can vary independently since the two pairs of branches are disjoint.

For a code schedule let its floor be the largest $f$ such that in every direction and at every interior point, the recorded Fisher information is at least $f$ times the full information. This definition is unchanged by invertible linear coordinate changes.

| Symbols per answer record | Best floor | Rule |
|---|---:|---|
| 1 | 0 | Discard |
| 2 | 1/4 | Cycle through four yes/no event tests |
| 3 | 1/2 | Alternate which pair of events to distinguish |
| 4 | 1 | Keep the event |

## The four events

Set $(s,t)=(U,V)$ on row 1 and $(V,U)$ on row 2, with $U,V$ from the earlier calculation. The four outcomes $(+,-),(-,+),(+,+),(-,-)$ have probabilities

$$\frac14(1+L,\ 1-L,\ 1+R,\ 1-R).$$

Call them $L+,L-,R+,R-$. Conditional on the event the original replies are uniform among four possibilities independent of the overlaps. Full information is diagonal with entries $1/[2(1-x^2)]$ for $x=L,R$.

At $R=0$ the earlier balanced middle-sign schedule retains $2(1-L^2)/(4-L^2)$ in the $L$ direction. Indeed its two conditional binary means are $L/2$ and $-L/2$ with derivative magnitude $1/2$. As $L$ tends to one this fraction tends to zero. The bit still identifies the parameter from exact probabilities.

## Achieving the floors

For two symbols ask whether the event equals a predetermined target, giving each target equal frequency. The two targets for coordinate $x$ have probabilities $(1\pm x)/4$. Their Bernoulli information values are $1/[(1\pm x)(3\mp x)]$. Giving each a quarter of the trials and dividing by full information yields

$$\frac{3-x^2}{9-x^2}.$$

This decreases from $1/3$ to a limiting $1/4$ as $|x|$ grows. No cross term arises. For three symbols, on half the trials distinguish both $L$ events while merging the $R$ events. Reverse the roles on the other half. Each diagonal entry is exactly halved. All these guarantees also hold as lower bounds when information is pulled back to common preparation parameters and summed across settings, by applying the inequality to each induced direction. Optimality here concerns the single column and setting.

## Why no predetermined schedule improves the guarantee

First consider deterministic partitions of the four events. Let $L$ tend to one with $R=0$. Only $L-$ becomes rare. If it is a singleton output, the divergent part of the full information survives and the retained fraction in the $L$ direction tends to one. Otherwise every used output has positive limiting probability and the fraction tends to zero. Each event can be made uniquely rare in this fashion. Thus the floor is bounded by the smallest frequency with which any one event is a singleton. A binary partition can isolate at most one event, a ternary partition at most two. Averaging over the four choices gives the upper bounds.

Any random channel from the events can be simulated by sampling a deterministic assignment independently of the preparation, drawing a proposed output for each possible event. Revealing this assignment can only increase information because forgetting it replaces the likelihood score by a conditional mean. The bound for mixtures therefore covers stochastic encoders and arbitrary splitting of equivalent replies.

## Exact tradeoff for one bit

If we require a floor of at least $f$ in $[0,1/4]$, the best possible least retained fraction at the complete copy is

$$\frac12-\frac{2f}{3}.$$

Indeed, in the revealed mixture, singleton tests must occupy a fraction $w\ge4f$. At the centre each such test has relative information trace $2/3$ by the Bernoulli formula. All other binary tests have relative trace at most one by the rank-one bound. The least relative eigenvalue is at most half the mean trace, hence at most $1/2-w/6$. Mix the four-target cycle with weight $4f$ and the middle-sign schedule with the remaining weight, balancing the rows. The result attains the centre bound and the required floor. Arbitrary real weights denote design probabilities, with rational weights implementable by fixed periodic schedules.

[Exact calculations](square_precision_floor.py) and [tests](test_square_precision_floor.py) check the projector coefficients, enumerate the partitions, and verify the interior formulas on a rational grid. The continuous bounds and the argument for random channels are written proofs. These are repeated-measurement precision statements and imply no physical record mechanism.

[Choosing the next question from earlier recorded bits](SQUARE_FEEDBACK.md) raises the asymptotic binary guarantee to 40%.
