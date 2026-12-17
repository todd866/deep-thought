# What a rotating population contributes to the timing game

Take the [two-reading game](SQUARE_TIMING.md). Keep the full one-reading state fixed, replace the discrete schedule by a smooth phase readout and ask what the difference between the two timing scores measures. For a rotating population the answer is the mean squared length of the weighted phase average, multiplied by a known sine. This can decrease as the population grows.

## A smooth source at fixed one-reading state

Let $Z(t)$ be a stationary complex process in the unit disk, invariant in law under a common phase rotation. At each reading use the mixture of the three four-qubit preparations V,F,O with probabilities

$$c(t)=(1+Re Z(t))/5,\qquad b(t)=(1+Im Z(t))/5,\qquad 1-c(t)-b(t).$$

They are valid because $c+b≤(2+√2)/5$. The label is independent and held fixed throughout a run. Given the phase history, use fresh independent preparations. The mean weights are 1/5, 1/5 and 3/5, exactly reproducing preparation I at every tick for either label.

Let $K(h)=E[\overline{Z(t)} Z(t+h)]$. Denote the success rates with joint access first and second by $p_1,p_2$. Stationarity cancels the linear terms in the timing difference. Common rotation symmetry gives $E[Z(t)Z(t+h)]=0$, so the two cross terms are opposite. Substituting in the timing law gives

$$p_2=0.61+Im K(h)/200,\qquad p_1=0.61-Im K(h)/200.$$

In particular the directional gap is $Im K(h)/100$, at most one percentage point in magnitude with this choice of readout. It is a correlation measurement. An equal mixture of opposite rotations can give a zero gap even at full coherence.

## More oscillators can erase the signal

For a common angular speed ω take $Z(t)=e^{iωt}\sum_j w_j e^{iφ_j}$ with nonnegative weights summing to one, and a rotation-invariant phase distribution. Write R for the modulus of the sum. Then $K(h)=e^{iωh} E[R^2]$. At a positive quarter turn the following gaps result.

| Phase law | Mean squared radius | Timing gap in percentage points |
|---|---:|---:|
| All aligned, uniform common phase | 1 | 1 |
| Independent uniform phases, equal weights | 1/n | 1/n |
| Independent uniform phases, arbitrary weights | sum of squared weights | sum of squared weights |
| Perfectly cancelling opposite pairs | 0 | 0 |

Independence kills all off-diagonal terms. The same proof for countably many weights uses absolute summability of the double series. If independent uniform phases rotate at different speeds, $K(h)=\sum_j w_j^2 e^{iω_j h}$. For a sequence of banks with maximum weight tending to zero, the timing gap vanishes uniformly in h. With correlated phases and one common speed the off-diagonal terms can survive. For equal weights and common expected pair cosine r the squared radius has expectation $1/n+(1-1/n)r$. No coupling dynamics have been assumed. These comparisons do not establish that a population learns to align.

## Three readings cannot tell steady coherence from intermittent coherence

Keep the same speed. Use two equal oscillators with a fresh uniform common angle per run. In one source their phase difference is always a quarter turn, giving $R^2=1/2$. In the other it is zero or a half turn with equal probabilities, giving $R^2=1$ or 0. The choice is held for the run. Both have a half-percentage-point timing gap at a quarter turn.

In fact **their entire conditional joint states agree through three readings at any prescribed times**. Each single-reading matrix is affine in Z and its conjugate. In a tensor product over k times, averaging the common angle kills every term except those with equally many Z and conjugate factors. The remaining terms depend only on moments $E[R^{2j}]$ for $2j≤k$. This argument also covers adaptive choices of times from previous classical outcomes by fixing each path, provided measurements do not feed back on the source.

At times separated by whole periods, measure the Y product of the [logical pair](SQUARE_REPEAT.md) with outcome y. The centred statistic $W=-5y-1$ has conditional mean $Im Z$. Its four-reading product has expectation $3E[R^4]/8$ by averaging the fourth power of a sine. The steady source gives 3/32, the intermittent source 3/16. These are population expectations and a single run cannot determine them. The logical Y product can be obtained from the product of Y on A, Y on C and X on D since $Y⊗X$ acts as logical Y on 00 and 11.

More generally the mean product over 2j such readings equals $\binom{2j}{j}E[R^{2j}]/4^j$. Thus the moments above are exactly the information about the radial law available to k-reading experiments at known common speed. Even all these moments leave the microscopic number of oscillators unresolved. One oscillator with a fluctuating amplitude R and uniform phase gives the same process.

[Exact checks](test_square_chorus.py) integrate polynomial moments over the circle and verify the matched preparations. The oscillators provide classical control of the quantum preparations. The model does not explain the origin of entanglement or select a spacetime dimension.

[Four-reading discrimination](SQUARE_COMPASS.md) quantifies how little the first detectable difference buys, even with adaptive sampling.

[Lean](SquareChorus.lean) verifies cancellation under four phase shifts, the rotation identity and the strict weighted fourth-moment gap in integer units. The probabilistic and physical reductions remain written arguments.
