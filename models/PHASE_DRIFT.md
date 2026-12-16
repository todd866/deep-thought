# What if the phase reference drifts?

The [three-bit direction test](PHASE_DIRECTION.md) survives an unknown common phase. An unknown slope is different. For the same discrete-time torus dynamics, taking a first difference of the three-phase relation gives a five-reading control.

For each run choose direction fairly and initialize uniformly. Phases are turns modulo one. The true forward sequence satisfies $x_{i+k}=d+\sum_{j<k}x_{i+j}$. Measure $y_i=x_i+A+Bi$, where the reference shift and slope are independent uniform turns, independent of the initial state and direction. Draw them once per run. The reverse experiment uses the same measurement schedule on the inverse dynamics.

| Reference | Earliest block length | Fewest readings in that block | Accuracy with one bit each |
|---|---:|---:|---:|
| Constant | $k+2$ | 3 | 62.500% |
| Linear | $k+3$ | 5 | 55.208% |
| Quadratic | $k+4$ | 7 | 52.118% |

The accuracy column describes a specified sign measurement and optimal decoding of those signs. The reading minimum allows exact phase sensors. For degree $r$ assume $k\ge r+2$. These counts apply within the earliest informative block. Wider spacings could change the minimum.

## A five-reading experiment

The three-phase residual is $y_i-2y_{i+k}+y_{i+k+1}=(1-k)B$. A uniform slope randomizes it. Subtract adjacent residuals to get

$$-y_0+y_1+2y_k-3y_{k+1}+y_{k+2}=0.$$

Read ticks $0,1,k,k+1,k+2$ with respective harmonics $1,1,2,3,1$. Record the cosine sign at each tick. Guess forward on positive product and backward otherwise. Forward signs have product mean $5/24$, reverse signs have mean zero. The accuracy is $53/96$. With exact phases the same five ticks identify direction almost surely, since a reverse run satisfies this equality with probability zero.

The equality cancels any fixed shift and slope. The **bit probabilities and the lower bound on readings** use the random reference law. For a fixed but unknown drift one can intentionally add an independent uniform reference polynomial before thresholding and discard it. This yields the same performance for every fixed drift. Conversely, averaging over nuisance parameters rules out a uniformly better-than-chance four-reading guarantee. A calibrated, known slope can simply be subtracted.

## Why the first relation determines the minimum

Use the forward shift $z$ on sequences and put

$$P(z)=z^k-\sum_{i=0}^{k-1}z^i,\qquad
R(z)=(z-1)^{r+1}P(z)=(z-1)^r(1-2z^k+z^{k+1}).$$

Add a degree-$r$ reference $\sum_{j=0}^r A_j\binom{i}{j}$ with independent uniform coefficients in turns. Binomial coefficients keep this well defined modulo one. The first $k$ measured phases are independent uniform even conditional on all reference coefficients. The next $r+1$ can equivalently be described by the first $r+1$ residuals $P(z)y$, since one solves for each new phase with coefficient one.

On binomial polynomials the action of $P$ is triangular with diagonal $P(1)=1-k$. This follows from $z\binom{i}{j}=\binom{i}{j}+\binom{i}{j-1}$. Its integer matrix is onto the continuous torus since its real determinant is nonzero. Thus the transformed coefficients remain jointly uniform. Evaluation at $0,\ldots,r$ is unit triangular, and the fixed $d$ translates the results. The first $k+r+1$ readings are therefore independent uniform. This argument need not hold for a finite alphabet.

One more reading is fixed by $R(z)y=0$. Its last coefficient is one. The law is uniform on that single constraint. Reversal reflects the constraint, because reversing a polynomial reference of fixed length preserves its uniform coefficient law by an invertible integer triangular change of variables.

The forward support consists of ticks $0,\ldots,r$ and $k,\ldots,k+r+1$. There are $n=2r+3$ nonzero coefficients. The two contributing binomial terms in the high block have matching signs. The reflected support contains $r+1$, which is absent from the forward support. Omitting any nonzero coefficient leaves independent uniform coordinates. To see this, the projected solution set is the entire smaller torus since multiplication by any nonzero integer is onto. Uniform measure projects to uniform measure. Hence every smaller set of readings is direction-blind. The forward support alone retains exactly one relation in forward runs and none in reverse runs.

## How much survives thresholding?

Multiply every selected turn by its signed coefficient. The cosine sign is unchanged by negation. The transformed forward turns are uniform subject to zero sum. Indeed the coefficient map is onto that subgroup by taking a preimage separately for each turn. Reverse turns are independent uniform. Every proper subset is independent in either direction.

Let $f_n$ be the density on the line of the sum of $n$ independent uniform variables on $[-1/4,1/4]$. Conditional on the first $n-1$ turns, the final turn must be their negative sum modulo one. Integrating over the positive half-circles gives all-positive probability $2^{-n}\sum_{j\in\mathbb Z} f_n(j)$. Expanding the sign indicators, the only potentially nonzero moment beyond the constant is the full product. Thus

$$\rho_n=\sum_j f_n(j)-1,\qquad p_{\rm correct}=\tfrac12+\tfrac14|\rho_n|.$$

The moment is positive for every such $n$. On the circle the two-fold density is triangular, strictly decreasing with distance from zero. Convolution with another centered half-circle preserves strict decrease: for $0<t<1/2$ its derivative is twice the old density at $t+1/4$ minus twice that at $t-1/4$, which is negative. So the wrapped density at zero exceeds its mean of one.

[Exact calculator](phase_drift.py) · [Tests](test_phase_drift.py). The tests build the phase recurrence independently, check integer matrix ranks, and recover sign-pattern probabilities by slicing a box in one lower dimension. This is an analytical result for a specified sensor and reference model. It does not establish a physical time coordinate, oscillator entrainment or a preferred spacetime dimension.

## A fixed deadline and a growing register

Keep the reference degree $r$ fixed and let $k$ increase. Put $N=k+r+2$, counting the initial reading as tick one. The two laws agree exactly on every prefix of length below $N$. They even agree on every fixed finite set of times once the register is large enough. The limiting observation law on two-sided paths is independent uniform turns in both directions. The bilateral shift on those paths is an invertible realization. This statement concerns the observed process, without identifying the underlying state spaces of different widths.

With exact phases, a known width and an expected duration budget $B\ge0$, the optimal accuracy allowing a guess at time zero is

$$\frac12+\frac12\min(1,B/N).$$

Indeed the event of reaching tick $N$ depends only on private randomness and earlier observations, so it has the same probability $p$ under either direction. All transcripts stopped earlier also have the same law. They can contribute at most $(1-p)/2$ correct answers. The rest contribute at most $p$, and $Np\le E[\tau]\le B$. To attain the bound, privately choose to wait for the exact relation with probability $\min(1,B/N)$, otherwise guess immediately. The duration counts elapsed ticks, including skipped ticks. This optimum does not apply to thresholded sensors.

Thus at fixed expected duration, even an adaptive observer loses the signal in the limit. At duration $N$ the exact-phase observer remains perfect for every finite width. The prescribed sign observer also retains a fixed advantage at that growing duration for fixed $r$. Increasing the number of coordinates alone does not guarantee a readable code. A response delay that grows with width can conceal it completely from a bounded observer.

## Delayed measurements and formal scope

[Four later readings](PHASE_SPARSE.md) suffice for linear drift. Their earliest possible last tick is $2k+2$, counting from zero. [PhaseDrift](PhaseDrift.lean) checks the sliding identity, cancellation for references with vanishing iterated difference, and the affine and five-reading specializations. The observation laws, support minima, probability integrals and stopping argument remain analytical.
