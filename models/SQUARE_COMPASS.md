# Four readings suffice, but by how much?

Guess which [rotating population](SQUARE_CHORUS.md) generated one block. Steady and intermittent alignment have equal prior probability. A,C,D have joint access, the angular speed is known and nonzero, and they can wait for any phase. They have no external phase reference for the initial angle. Their goal is to identify the source, independently of the bit s used to prepare the readings. The bit is held fixed throughout a block.

| Information about s | Four times chosen in advance | Four times chosen adaptively |
|---|---:|---:|
| Fair and hidden | $1/2+3/80000$ | $1/2+√3/40000$ |
| Known for calibration | $1/2+3√2/80000$ | $1/2+√6/40000$ |

These are optimal success probabilities for this readout. In the hidden case a schedule chosen from the previous answers improves success from 50.00375% to about 50.00433%. These are theoretical population probabilities. Neither schedule gives a useful single-block classifier in isolation.

## Reduce the experiment to a random choice of axis

All the [logical two-qubit states](SQUARE_REPEAT.md) are diagonal in one basis, so recording both product signs x,y loses no information. Even a protocol with quantum memory can be simulated by first drawing these classical labels and then supplying the corresponding fixed basis vectors. Timing choices are classical and do not disturb the source.

Write the phase as θ+t with θ uniform and t the chosen advance. For known s absorb its sign in x. At radius R the probability of a pair of signs is

$$\tfrac14[1+(x-y)/5+(√2 R/5)\cos(θ-α)],\qquad α=arg(x-iy)-t.$$

For every fixed transcript, including its timing choices, only the degree-four term differs between sources. Their fourth radial moments differ by 1/4. The absolute difference of transcript probabilities is therefore $4^{-4}|H|/625$ where

$$H=E_θ\prod_{j=1}^4\cos(θ-α_j).$$

When s is hidden, replace H by its average under simultaneously reversing the four x signs. Success is $1/2+E|H|/2500$ with this replacement when applicable. Here the outer average uses **uniform counting of transcripts**, because the probability difference already includes the factor $4^{-4}$. It is not an assumption that hardware outcomes occur uniformly.

Modulo π, each α is one of two perpendicular axes with equal counting weight. Keep the actual signs for the final likelihood decision. Reversing x rotates each angle by plus or minus π/2 according to the axis. Each surviving Fourier term has two positive and two negative exponents. Hence the reversal multiplies H by the product of the four axis signs. With s hidden, only an even number of second-axis outcomes survives. This applies path by path because the chosen times are the same for the two hypotheses about s within the observed transcript.

## Adaptive optimum

After three readings put $S=\sum_{j=1}^3 e^{-2iα_j}$ and $B=e^{i(α_1+α_2+α_3)}S$. Expanding the four cosines gives $H=Re(e^{-iα_4}B)/8$. Under uniform counting each summand of S has conditional mean zero and unit modulus, hence $E|S|^2=3$. The mean length is at most √3. It reaches √3 by choosing each new doubled axis perpendicular to the running sum before the random sign is revealed. The squared length then increases by exactly one.

For known s, choose the last pair of axes so the two projections of B have equal absolute values. The conditional mean absolute H is then $|S|/(8√2)$, maximal by Cauchy–Schwarz. For hidden s only one of the two final axes survives. Align that projection with B, giving $|S|/16$ after averaging. A zero running sum allows any next axis.

## Fixed times

For the four nominal first axes form the three signed sums with two pluses and two minuses, choosing the first sign positive. Call them d₁,d₂,d₃. For even axis parity the eightfold H is a signed sum of the three cosines of these angles. For odd parity use the sines. Up to an overall sign the four sign patterns occur equally often in each class. This follows by toggling pairs of axes in the cosine expansion.

For three coefficients with absolute values a,b,c, the mean absolute signed sum is $L(a,b,c)=\max(a,b,c,(a+b+c)/2)$ by enumerating four signs up to negation. With s hidden the mean absolute H is $L(|\cos d|)/16≤3/32$, attained by equal advances modulo a turn. With s known it is $[L(|\cos d|)+L(|\sin d|)]/16$. Two maxima of single coordinates sum to at most two. One single coordinate and one half-sum give at most $1+√5/2$. Two half-sums give at most $3√2/2$, the largest bound. Shifting one reading by an eighth turn makes all three absolute cosines and sines equal to $1/√2$ and attains it.

[Enumeration](test_square_compass.py) checks the sign classes, integrates the full outcome probabilities under representative adaptive schedules and verifies the four optima. Other preparation strengths, correlations between preparations or access to B would change the experiment.

## A lower bound on independent repetitions

Suppose the same unknown source is used for N fresh independent four-reading blocks. The common phase and the alignment choice are freshly sampled each block. Allow the known-label calibration setting, arbitrary classical timing feedback, and free access to the complete logical basis outcomes. Even then, **at least 669,051 blocks** are necessary for 75% success with equal prior. This lower bound does not apply to longer coherent runs or stronger readouts.

For each transcript let p and q denote the steady and intermittent probabilities. Since $|H|≤3/8$ from the three cosine terms, $|p-q|≤3/1280000$. The intermittent law puts half its mass at radius zero, so $q≥\tfrac12\prod_j[(5+x_j-y_j)/20]$. The sum of the reciprocals of the four one-reading probabilities at zero radius is $368/21$. Therefore

$$\sum (p-q)^2/q≤2(3/1280000)^2(368/21)^4=η.$$

For any history, the conditional second moment under q of the next likelihood ratio is at most $1+η$. Iterating gives a second moment at most $(1+η)^N$ for the whole ratio. Subtract one and apply Cauchy–Schwarz to see that total variation is at most $\sqrt{(1+η)^N-1}/2$. A 75% success rate requires total variation at least one half, so $N≥\log(2)/\log(1+η)$. The test checks the integer lower bound using rational bounds on the logarithms. The bound is necessary, with no guarantee of success at that sample size.

[Keeping the same trajectory](SQUARE_DWELL.md) across many readings changes the sample requirement.
