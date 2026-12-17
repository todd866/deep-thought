# Which one-bit phase readings reveal direction?

A reversible map on a $k$-torus has independent uniform readings at **every pair of distinct ticks**. Three one-bit samples suffice to tell forward from reverse with probability **5/8** for $k\ge3$. The same sample times and bit count give only 1/2 if the middle sensor uses the fundamental frequency. This is a calculation about a specified discrete-time model. There is no synchronization mechanism or physical measurement postulate in it.

## Hold the dynamics and the number of bits fixed

Use turns in $\mathbb R/\mathbb Z$. Start with $k$ independent uniform phases. At each tick shift the state left and append

$$x_{i+k}=d+\sum_{j=0}^{k-1}x_{i+j}\pmod1.$$

This affine torus map is invertible. Subtract the retained terms and $d$ to recover the dropped phase. It preserves uniform measure because conditional on all retained phases the appended value is a translation of an independent uniform phase.

For any positive lag smaller than $k$, independence holds by initialization. For every lag at least $k$, the coefficient of $x_{k-1}$ in the later phase is a positive integer by the additive recurrence. A positive integer multiple of a uniform phase is uniform even after conditioning on $x_0$ and all other initial phases except $x_{k-1}$. This proves pair independence at every lag. It does not imply mixing of all orders for these finite observation patterns.

Choose forward or inverse iteration fairly, with a fresh uniform state independent of the choice. In both cases sample at ticks $0,k,k+1$. The sensors return the signs of cosines, with the middle phase multiplied by a positive integer $h$ before thresholding. Write $s(t)=\operatorname{sgn}\cos(2\pi t)$, ignoring null boundaries. The three recorded bits are

$$A=s(x_0),\qquad B=s(hx_k),\qquad C=s(x_{k+1}).$$

The sparse schedule is fixed independently of direction. Applying a different channel to a stored time series before reversing it could disclose the schedule itself.

## The third moment is the whole signal

Successive windows imply $x_{k+1}=2x_k-x_0$. Forward phases therefore have the form $(X,Y,2Y-X)$ for independent uniform $X,Y$. By stationarity the reverse samples have the law of $(x_{k+1},x_1,x_0)$. For $k\ge3$, conditioning on $x_0,x_1$ still leaves $x_k$ uniform because the initial state has at least one additional independent phase. Hence the reverse triple is independent. At $k=2,d=0$ the reversed triple is $(x_0+2x_1,x_1,x_0)$. Evenness of the cosine makes the two bit laws identical by reflecting the first independent phase. Width matters.

The forward bits are fair and pairwise independent. Expanding the three indicators gives

$$P(A=a,B=b,C=c)=\frac{1+abc\,\rho_h}{8},\qquad \rho_h=E[ABC].$$

Reverse probabilities are all $1/8$. With equal priors the best accuracy is $1/2+|\rho_h|/4$. Conditioning on $Y$ gives the endpoint correlation

$$T(2Y)=E[AC\mid Y],\qquad T(u)=1-4\,\mathrm{dist}(u,\mathbb Z).$$

Indeed the two half-circle signs disagree on length twice the distance to the nearest integer. The best middle sign is the sign of $T(2Y)$, exactly $s(2Y)$ away from its zeros. Its correlation is the mean absolute triangle height $1/2$. This maximizes accuracy among balanced binary functions of the middle phase with these endpoint sensors. For $h=1$, shifting $Y$ by half a turn negates the middle sign while preserving both endpoints, so the signal vanishes.

## Harmonic selection and a noise control

All odd $h$ cancel by the same shift. For $h=2m$ put $U=2Y\bmod1$. Then $\rho_h=E[s(mU)T(U)]$. Conditional on $mU=v\bmod1$ the mean triangle height is

$$H_m(v)=\frac1m\sum_{j=0}^{m-1}T((v+j)/m).$$

Even $m$ gives zero by pairing terms half a turn apart. For odd $m$, on $0<v<1/2$ there is one more descending branch than ascending branch, so the derivative is $-4/m^2$. On $1/2<v<1$ it is $4/m^2$. Continuity and zero mean give $H_m=T/m^2$. Consequently

$$\rho_h=\begin{cases}2/h^2 & h\equiv2\bmod4,\\0&\text{otherwise.}\end{cases}$$

Harmonics 1, 2 and 6 give accuracies $1/2,5/8,37/72$. Independent flips of each recorded bit with probability $r$ multiply the third moment by $(1-2r)^3$. With the optimal middle harmonic and $r=0.1$ the best accuracy falls to 56.4%. Common drift or correlated errors require a different calculation.

[Exact polygon integration](phase_direction.py) clips the unit square by all three threshold bands. [Tests](test_phase_direction.py) compare the eight rational areas for harmonics 1 through 14, check pair laws and propagate bit errors. The continuous probability proof is analytical. The [finite clock](SQUARE_HORIZON.md) has a related recurrence but a different observation law.

[Drifting phase references](PHASE_DRIFT.md) show why the three signs tolerate a shared phase shift and how five readings recover a direction signal in a uniformly randomized linear reference.

### Can calibrated errors erase direction?

At harmonic two and k ≥ 3, write + for a positive clean triple product. Its forward and reverse probabilities are 3/4 and 1/2. Require the entire three-bit error law in each direction to be independent Bernoulli(r) across positions, with 0 ≤ r ≤ 1/2. Its odd-error probability is q = (1−(1−2r)³)/2. Independence across positions alone leaves open how errors depend on the signal.

**One common rule on the clean bits.** Let u and v be the probabilities of an odd error averaged over the positive and negative classes respectively. Both classes are internally uniform in either direction. Calibration gives (3u+v)/4 = (u+v)/2 = q, forcing u = v = q. The output product alone therefore achieves 1/2 + (1−2q)/8 accuracy, or 56.4% at r = 0.1. Other features may help. Independent noise attains this lower bound.

**One common rule with joint access to exact phases.** The forward phase constraint Z = 2Y−X modulo one holds surely forward and with probability zero in reverse. A rule seeing all three phases can branch on that equality without being given the direction. This is a deliberately strong observation model requiring joint processing and exact resolution.

Let z be the probability of + and odd error together. The output positive probability is P(+) + q − 2z. The forward-minus-reverse gap can shrink by at most 2q. Set z to zero in reverse and min(q,1/8) forward. These choices fit the two class masses. Given the selected error parity, sample the original product error law conditional on that parity, independently of the bit string within its sign class. Each output sign class stays uniform because XOR with a fixed error permutes classes. Thus the best possible classifier under this least informative channel has accuracy exactly

    1/2 + max(0, 1/8 − q).

At r = 0.1 both directions give output positive probability 0.744 and identical eight-cell laws. The [exact test](test_phase_coupling.py) checks both output tables and every error pattern. This shows why a calibration experiment must specify what the readout can access. The equality-based rule is not a model of three isolated local sensors.

### Finite phase resolution suffices

At harmonic two with k ≥ 3 and 10% errors, a common randomized readout can erase the entire direction signal using **three bits per phase**. This is the minimum among equal-width binary refinements of all three sign sensors with bins starting at −1/4 turn. Only the final three corrupted signs are available to the decoder. The readout can use all three bin indices jointly. These roles matter.

Write U = 2Y modulo one. Divide X,U,Z into n = 4 or 8 bins each. The forward relation Z = U−X makes the bin triple (i,j,k′) compatible precisely when (k′−j+i) mod n is n/4−1 or n/4, up to null boundaries. For fixed i,j the fractional offsets are independent uniform and either ordering has probability one half. Thus the forward law is uniform over 2n² compatible triples. The reverse law is uniform over n³ triples, so its compatible part is exactly c = 2/n times the forward law.

Let q = 0.244 be the calibrated odd-error probability. Let zF and zR denote the joint probability of a positive clean product and odd error in each direction. Every common readout satisfies zR ≥ c zF because the compatible cells share the same rule. Hence the forward-minus-reverse output positive gap is at least 1/4 − 2(1−c)q. For four bins this is 0.006, giving accuracy at least 0.503.

For attainment, on compatible triples use odd errors with probability 4q/3 for positive product and zero otherwise. On incompatible triples the reverse positive and negative masses are P = 1/2−3c/4 and M = 1−c−P. Allocate odd mass z = max(0,(1−c)q−1/8) to the positive group and (1−c)q−z to the negative group, dividing each by the corresponding group mass to get probabilities. Sample the error vector from the original product law conditioned on its selected parity. Both directions retain the exact same product error law. Within either product class the sign strings stay equiprobable, so no finer test improves on the product test. The [exact enumeration](test_phase_coupling.py) checks all error and output cells.

| Internal bins per phase | Least possible optimal direction accuracy |
|---|---:|
| 2 (sign only) | 56.4% |
| 4 | 50.3% |
| 8 | 50% |

Finer aligned binary grids can discard extra bits. The result concerns the least informative admissible readout. Giving the decoder itself more data cannot reduce its optimal accuracy.

[Lean](PhaseDirectionGrid.lean) checks a resolution-independent obstruction. Suppose the reverse distribution on the information available to the readout contains a copy of the forward distribution of mass c. Equivalently, every event has reverse probability at least c times its forward probability. Applying the same randomized rule preserves this inequality. With the above calibration, equality of the two output laws requires c ≤ 119/244 (about 48.77%). Four bins retain a 50% copy, which already precludes erasure. Eight retain a 25% copy. Passing this necessary test alone does not guarantee erasure.

The formal checks cover the contrast inequality given the overlap premise, the four-bin accuracy floor, the necessary overlap threshold and the aggregate allocation arithmetic. The phase geometry is a written argument. The full output distributions are checked by exact Python enumeration.

### Six bins suffice outside binary refinements

For equal bins starting at −1/4 that preserve the sign, the number of bins must be even. The smallest such count permitting erasure at 10% error is **six**. The two- and four-bin lower bounds above give necessity.

Let h = (k′−j+i) mod 6. Conditional on the first two indices, h forward is the floor of 1.5 plus the difference of two independent uniform fractional offsets. The triangular density gives probabilities (1,6,1,0,0,0)/8. Reverse triples are uniform. Among 216 triples the central layer h = 1 has 28 positive products, giving forward mass 7/12 and reverse mass 28/216. The reverse-only layers h ≥ 3 have 32 positive and 76 negative products.

Use the following common rule with q = 0.244. On central positive triples select odd errors with probability q/(7/12). On reverse-only positive triples use (q − 1/8 − 2q/9)/(32/216), and on reverse-only negative triples use (1/8)/(76/216). Use zero elsewhere. As above, sample errors from the original product law conditioned on selected parity. The central contribution to reverse odd mass is 2q/9. This yields total odd mass q in both directions with positive-product odd masses q and q−1/8.

[Exact enumeration](test_phase_coupling.py) verifies every error probability and every output probability. Each positive output string has mass 506/4000 and each negative one 494/4000 in both directions. This minimum is for equal sign-preserving bins and joint processing. Unequal partitions and isolated sensors are separate questions.

### Isolation prevents complete erasure at 10%

Let each sensor see only its own phase, with no communication or memory between readings. Allow arbitrary phase resolution and a shared random seed independent of the phases and direction. Include private randomness in the seed. In each direction require the unconditional joint flip distribution to be the product of three Bernoulli(0.1) laws. Flips may depend on the local phase.

Let F and R be the forward and reverse **means of the product of the three reported signs**. Forward, the clean mean is 1/2. An odd number of flips has probability 0.244. If b is the probability of a negative clean product together with odd flips, then F = 1/2 − 2(0.244) + 4b ≥ 0.012.

Reverse, the three phases are independent uniform even after conditioning on the seed. A fair clean sign flipped with conditional probability a has absolute mean at most 2a. Conditional independence therefore bounds the reported product mean above by 8 times the conditional probability of all three flips. Averaging gives R ≤ 8(0.001) = 0.008. Guessing forward on a positive product achieves 1/2 + (F−R)/4 ≥ **50.1%**. This floor need not be sharp. [Lean](PhaseDirectionLocal.lean) checks the local bias and product inequalities and the finite-seed average given the conditional quantities. The conditioning argument is written.

The 56.4% rate for noise independent of the phases is not universal under isolation. Flip the first two signs when their respective phases X and U lie within 1/40 turn of either 0 or 1/2. Flip the last independently at 10%. X and U are independent uniform in either direction, so the full flip law is unchanged. Each peak event contributes 0.095 to the forward clean product expectation restricted to that event, by integrating the triangle height. On their intersection the product is positive. Thus F = (0.5 − 4(0.095) + 4(0.01)) × 0.8 = 0.128. Reverse signs stay independent and fair. [Exact 40-bin enumeration](test_phase_coupling.py) gives optimal accuracy **53.2%**. The six-bin erasing channel uses joint access and therefore lies outside this model.

### Independent local randomness narrows the range

With private independent seeds and the same exact calibration, the least achievable optimal accuracy lies between **51.10% and 51.42%**. The following argument uses locality on the forward phases as well as the reverse phases.

Write N for a negative clean product, Iᵢ for the flip indicator and dᵢ for the distance in turns to the nearest absolute cosine peak (0 or 1/2). Each dᵢ is uniform on [0,1/4]. Conditional on any one phase, the triangle calculation gives P(N | phase i) = 2dᵢ. Private randomness preserves this identity given the local flip. Put D = Σ E[Iᵢdᵢ] and T = Σ E[Iᵢ(dᵢ−1/40)₊]. For each sensor the clipped distance integral at flip mass 1/10 is minimized by selecting the nearest tenth of the phases. Thus D−T ≥ 3 × 4 ∫₀^(1/40) x dx = 3/800.

On N every pair satisfies dᵢ+dⱼ ≥ 1/4. Otherwise the signed sum or difference giving the remaining phase lies within a quarter turn of the peak whose sign is the product of the two signs. Hence each negative pair flip costs at least 1/5 in summed excess distances. The two phases in any pair are independent, as are their private seeds. Multiplying by IᵢIⱼ and averaging therefore bounds S = Σᵢ<ⱼ P(N and both flip) by 5 × 2 × (1/10) T = T. Expanding odd parity by inclusion-exclusion gives b = 2D−2S+4P(N and all flip) ≥ 3/400. Substitution in the preceding contrast bound gives 0.5085. [Lean](PhaseDirectionLocal.lean) checks the excess inequality and final arithmetic. The geometric and expectation steps are written.

For an initial 51.85% example, keep the two peak-triggered sensors above. The third flips with probability 0.4 at distances between 1/40 and 2/40 and 0.6 between 2/40 and 3/40, otherwise zero. Given both peak flips, the difference of two independent offsets uniform on [−1/40,1/40] lands in the first of those bands with probability 1/4 and never in the second. This makes the triple flip probability exactly 0.001. The [40-bin test](test_phase_coupling.py) checks all eight flip probabilities in each direction and optimal classification over all eight outputs. The shared-seed case still has the weaker 50.1% guarantee.

### Optimal translated peak windows

For each of X, U and Z, shift both absolute cosine peak windows by the same signed amount within that sensor. Denote the three shifts by x, u, z, each of magnitude at most 1/40 turn. Each window has width 1/20. Flip exactly inside those windows. Half-turn symmetry keeps the output bits balanced. Pairs stay independent in both directions and the reverse triple stays uniform.

Write d = 20|x−u+z|. Given flips on X and U, their offsets in window widths are independent uniform on [−1/2,1/2]. Their difference has density 1−|v| on [−1,1]. Since Z = U−X, integrating over [d−1/2,d+1/2] gives the conditional probability of a third flip. No neighboring peak can enter this range. The result is 3/4−d² for d ≤ 1/2 and (3/2−d)²/2 otherwise. Matching all three flip probabilities jointly requires this to equal 1/10 because pairs already match. Thus d = 3/2−1/√5.

Every flipped phase is within 1/20 of a peak, so a negative product cannot have two flips. The previous distance integral gives D = 3/800 + 2(x²+u²+z²), hence b = 2D. The optimal decoder accuracy is 0.5105 + 4(x²+u²+z²). The squared sum is minimized by x = z = d/60 and u = −d/60, yielding **51.4194531%** to seven decimal places. This is optimal only within this translated-window family.

[Lean](PhaseWindowOpt.lean) checks the overlap constraint, quadratic inequality and strict 51.42% ceiling given the formulas. The [400-bin test](test_phase_coupling.py) separately uses rational shifts +7, −7 and +7 bins, changing the last shift to +8 with probability 1/17. It enumerates the forward output and error distributions and verifies an accuracy below 51.42% with exact calibration. The following argument improves the lower endpoint for general private sensors.

### The cost of matching triple flips

Keep independent private randomness. No window shape is assumed for the actual rules. Let Jᵢ indicate the centered region dᵢ ≤ h = 1/40. Define αᵢ = P(Jᵢ = 1, Iᵢ = 0) and Cᵢ = E[Jᵢ(1−Iᵢ)(h−dᵢ)]. Write A and C for their respective sums. Since Iᵢ and Jᵢ both have mass 1/10, replacing a missing centered flip by a flip outside costs exactly h−dᵢ in clipped distance. Hence D−T = 3/800 + C. The earlier bound S ≤ T gives b ≥ 3/400 + 2C, including when negative pair flips occur.

**Triple constraint.** Given one phase inside its centered region, the other two centered events have joint conditional probability 1/10−2dᵢ. Indeed, the two intervals of width 1/20 on the half-turn circle overlap in length 1/20−dᵢ. Conditioning also on the local seed leaves this unchanged. Integration gives centered triple mass 0.0075. Actual triple mass is 0.001. A missing centered triple requires at least one missing centered flip, so the union bound gives

    0.0065 ≤ Σ E[Jᵢ(1−Iᵢ)(0.1−2dᵢ)] = 0.05 A + 2C.

The missing mass has density at most 4 in distance. Among densities with total αᵢ the cheapest fills the strip nearest h, giving Cᵢ ≥ 4∫₀^(αᵢ/4) t dt = αᵢ²/8. Thus A² ≤ 24C. Together these imply C ≥ 0.0005.

**Reverse bias.** Let x,y,z be the absolute differences between positive-sign and negative-sign flip masses at the three sensors, ordered with x smallest. Each lies in [0,0.1]. For imbalance x the less-flipped sign has at most 0.05−x/2 flips and centered mass 0.05. At least x/2 of its centered mass is missing. Its distance density is at most 2, so the same strip calculation costs at least x²/16. Consequently x²+y²+z² ≤ 16C. Reverse independence gives |R| = 8xyz.

The product decision therefore achieves at least 0.5105 + 2C − 2xyz. If x ≤ 0.055, then 2xyz ≤ 0.055(y²+z²) ≤ 0.88C. Otherwise C ≥ 3(0.055)²/16 and 30xyz ≤ x²+y²+z² by summing 10xyz ≤ yz and its cyclic versions. Both cases give **at least 51.10%**. The remaining gap is below 0.32 percentage points. [Lean](PhaseDirectionCost.lean) checks the scalar inequalities. The conditional probability, density and union arguments are written proofs.

### Calibration needed to separate local and joint readout

The shared-seed isolation argument only needs two population rates. Let q be the probability of an odd number of flips on forward trials and t the probability of three flips on reverse trials. The clean phase laws, memoryless isolation and randomness independent of the phases are still required. The errors can be correlated and their distributions can differ by direction.

Since F ≥ 1/2 − 2q and R ≤ 8t, **q + 4t < 1/4** suffices for a detectable direction signal. With upper bounds q ≤ 0.244 + δq and t ≤ 0.001 + δt, the product decision achieves at least 0.501 − δq/2 − 2δt. [Lean](PhaseDirectionLocal.lean) checks these implications given the two moment inequalities.

| Upper bound on forward odd flips | Upper bound on reverse triple flips | Guaranteed accuracy |
|---|---|---|
| 0.244 | 0.001 | 50.10% |
| 0.245 | 0.0011 | 50.03% |
| 0.245 | 0.00125 | 50.00% |

Equal absolute uncertainty in both rates must be below 0.0004 for this bound to stay strictly above chance at the nominal values. These are sufficient tolerances for the inequality. Crossing the boundary does not demonstrate erasure. Record the clean and reported triples together, split by direction, and use simultaneous upper confidence bounds for the two error events before claiming an experimental separation. Separate per-sensor error rates cannot substitute for these joint events.

### Sequential calibration under a fixed sampling plan

Pair one forward and one reverse trial before inspecting either. Let Q indicate odd forward flips and T indicate three reverse flips. Start at wealth one. Multiply by 1 + (1/4 − Q − 4T)/100 per completed pair. The [checker](phase_calibration.py) takes cumulative counts in order 00, 10, 01, 11 and certifies when wealth reaches 20. Record the first crossing. Use one prespecified run without resets, selective pairing or discarded observations.

Under the null that the conditional expectation of Q + 4T given past pairs is at least 1/4 at every step, the factors are positive with conditional mean at most one. Freezing wealth after the first crossing therefore keeps expected wealth at most one by induction. At any horizon the crossing probability is at most 1/20, hence also over unlimited monitoring. Within-pair independence is unnecessary for this false-positive bound. Independent repetitions at fixed rates are one way to satisfy the conditional premise. A long-run average alone does not suffice.

**Power under the nominal alternative.** Assume independent pairs and independent events within each pair with q = 0.244 and t = 0.001. The four factors are (401,397,385,381)/400. The expected log growth reaches log 20 at about 302,000 pairs. This is neither a guaranteed crossing nor a stopping-time quantile.

At 1,900,000 pairs the probability of certification is at least 95% under those assumptions. Write u for the expected inverse square root of one factor. The expected inverse square root of wealth is u raised to the number of pairs. The rational log enclosures ensure wealth at least 21 triggers certification at this horizon. Markov's inequality bounds failure by √21 times u raised to that power. The [exact test](test_phase_calibration.py) checks the bound using integer square roots rounded upward and a truncated positive binomial expansion of the reciprocal power. This is a sufficient sample size. No physical trials were run. The test addresses calibration only, with isolation and the phase laws still separate assumptions.

[The Lean proof](PhaseCalibration.lean) models the four possible outcomes at each history with a fresh conditional probability vector. It proves a crossing probability bound of w/20 from any current wealth w ≥ 0 before stopping, then takes the supremum over all finite horizons starting at one. The recursion absorbs crossings, so this includes paths which cross early and would later fall below 20. Interpreting the supremum as the probability of ever crossing uses continuity from below. The Python logarithm enclosures and the nominal power calculation are separate from this proof.

### Power with dependent trials

The same stopping rule has at least 95% probability of certification by **2,100,000 pairs** if after every history the next pair satisfies P(Q=1 | past) ≤ 0.244 and P(T=1 | past) ≤ 0.001. This allows dependence between Q and T and history-dependent changes to their joint law. Unconditional marginal limits alone do not suffice.

The inverse square root of the factor increases in either flag, so raising the two rates to their caps by randomizing zeros to ones can only increase its expectation. At the caps the expected inverse root is affine in the joint mass of 11, hence bounded by the larger endpoint value at 0 or 0.001. [Lean](PhaseCalibration.lean) checks the four rational upper enclosures and a uniform conditional expectation bound of 0.99999781. Iterating conditional expectation bounds the expected inverse square root of the unstopped wealth by this number raised to the horizon. A path with no crossing has terminal wealth below 21 under the checker’s rounding allowance. The same Markov argument applies. The [exact test](test_phase_calibration.py) checks both endpoint laws with the rational enclosures and the 2.1 million horizon. This sufficient horizon does not establish that dependence requires extra trials.

### Why the conditional null matters

Choose a hidden lane uniformly from four. Set T to zero. Only lane 0 has Q
for the first 1,200 pairs, then only lane 1 for 5,000 pairs. Keep rotating
every 5,000 pairs. Each tick has marginal Q probability 1/4, and every
trajectory has limiting Q frequency 1/4. Yet lanes 1–3 cross 20 by pair
1,200 and lane 0 by pair 6,200. The chance of ever crossing is 100%.
History reveals information about the lane, violating the conditional
premise of the 5% guarantee. See the exact integer checks in
[test_phase_calibration.py](test_phase_calibration.py).

### Marginal rates can also hide a signal

Choose one of 1,000 lanes uniformly for 2,100,000 pairs. In each of 244
groups of four, rotate a single Q flag through the group. In a separate
group of 16 rotate a single T flag. Leave eight lanes clear. Each tick
has exactly the advertised marginal rates 0.244 and 0.001.

Only the eight clear lanes cross, giving **0.8% power**. Each complete
four- or sixteen-tick period in the other lanes multiplies wealth by
less than one. Even fifteen consecutive clear ticks cannot reach 20
from one. [Lean](PhaseCalibrationBoundary.lean) checks these prefix
bounds and the earlier null endpoints. The [regression test](test_phase_calibration.py)
checks the phase offsets and the checker's rational scores.

Even long-run frequencies on each trajectory can match both caps.
After each full experiment shift every lane label by one modulo 1,000.
The horizon is divisible by both periods, so each trajectory visits
every role equally over a full cycle of experiments. This leaves the
first experiment unchanged. The 95% guarantee requires conditional rates.

### Exact value of the marginal testing game

Suppose a detector sees only paired flags and may randomize and stop at
any time. Require at most 5% probability of ever declaring a signal under
every law with E[Q + 4T] ≥ 1/4 at each tick. Under the alternative require
P(Q) ≤ 0.244 and P(T) ≤ 0.001 at each tick. Allow arbitrary dependence
over time and within each pair. The best guaranteed detection probability
is **594/11875 ≈ 5.0021%**, for any positive horizon, even unlimited time.

For the upper bound, draw 00, 10 or 01 with weights 755, 244 and 1 out
of 1,000 and repeat that pair forever. This is an admissible alternative.
A null law runs exactly that experiment with probability 2375/2376 and
otherwise repeats 11 forever. Its mean score at every tick is exactly
1/4. Thus the null rejection probability is at least 2375/2376 times
the alternative rejection probability, regardless of how the detector
uses history. Dividing the 5% limit by that weight gives the ceiling.

For attainment, on the first score x = Q + 4T declare a signal with
probability (5−x)/95, otherwise never declare one. By linearity the
expected rejection probability is at most 1/20 under the null and at
least (5−0.248)/95 under the alternative. This deliberately uninformative
rule shows how little the assumptions buy. The earlier 0.8% example
concerns a particular checker that also violates the marginal size limit.

[Lean](PhaseMarginalGame.lean) checks the mixture rates, upper inequality
for arbitrary rejection probabilities on the four constant streams, and
the matching one-step rule. The reduction of sequential procedures to
these probabilities is the argument above. This game imposes no
pathwise frequency limits or sensor constraints. For finite horizons
one can also impose limiting frequencies by appending periodic tails
after the horizon, with independent uniform starting phase and the
required frequencies. That extension does not cover an infinite horizon
with pathwise constraints.

### A single invertible orbit still reaches the same ceiling

Restrict both classes to finite cycles with a uniformly random starting
state and one fixed flag pair per state. The state advances one step.
Every orbit visits every state, so the process is stationary and ergodic
and its pathwise frequencies match its marginals. The update has an inverse.
This does not require detailed balance or invariance under time reversal.

The detector sees flags alone, uses independent private randomness and
must be the same for every unknown, unbounded period. Its positive decision
must occur at a finite tick. The exact value remains **594/11875**.
The first-tick rule above still attains it. Here is the upper bound.

* Fix the alternative word A of 755 zeros, 244 ones and one four, in
  score notation. Its mean is 248/1000. Let p(h) be the probability of
  declaring by tick h on the uniform-phase repetition of A.
* For any integer k > h, make one null cycle of 2375k copies of A followed
  by 1000k fives. Its mean is exactly 1/4. Each of the first 2375k − h
  copies has all 1,000 starting offsets available with identical first h
  observations to the corresponding alternative offsets. Coupling the
  private coins gives identical decisions by h for each matched start.
* Sum over those starts and discard the remaining nonnegative contributions.
  The null probability by h is at least (2375k − h)p(h)/(2376k).
  Its upper bound is 1/20 because the same procedure controls false
  declarations on every null cycle. Take k arbitrarily large at fixed h.
  Then p(h) ≤ 594/11875. The events of declaring by h increase to the
  event of ever declaring at a finite tick, so the bound passes to it.

In the product topology on records, a declaration with fixed coins is an
open event, witnessed by a finite prefix. In contrast, an observer given
the completed infinite record can separate these cycles perfectly by the
limiting mean. Even a known common upper bound B on both periods suffices
for perfect finite detection in at most 2B−1 ticks (below). The obstruction
is the lack of a uniform time scale, even for a single cyclic orbit.

[Lean](PhaseCycleGame.lean) checks prefix equality, null arithmetic and
the two bounds given the counting inequality. [The counting proof](PhaseCycleCount.lean)
now derives it directly for any nonnegative function of the observed prefix
whose uniform-phase mean on each padded null is at most 1/20. Interpreting
this function as the conditional probability over private coins, and its
supremum after averaging as eventual detection, uses the argument above. [Tests](test_phase_calibration.py) exercise boundary
offsets including windows longer than the alternative period.

### Detection with a known period bound

Suppose two candidate cycles of lengths p and q agree on their first
p+q−1 ticks. Fill a p by q rectangle with the score at tick i+j,
indexing from zero. Each column contains one full p-cycle and each row
one full q-cycle. Averaging either way gives the same mean. This works
for each flag separately too. Thus 2B−1 ticks identify both rates for
any noiseless periodic source with period at most B.

[The detector](phase_calibration.py) finds the shortest compatible period
in linear time using the prefix function. It returns True for the
alternative, False for the null and None for rates between the classes.
It rejects a prefix incompatible with the bound. A compatible prefix
cannot certify future periodicity.

For B = 41m, repeat 30m zeros and 10m ones under the null. Append m
zeros to that word before repeating under the alternative. The Q rates
are 1/4 and 10/41 respectively, with T absent. The first 70m ticks
agree. These starts have positive probability under uniform phase, so
zero error at that horizon is impossible. This proves linear growth for
perfect fixed-horizon detection, without claiming the optimal constant.
The [tests](test_phase_calibration.py) cover this family and exhaust
all words for bounds one through six. [Lean](PhaseRectangle.lean) checks the rectangle identity and exact mean equality.

### Adversarial substitutions

Allow at most e score substitutions anywhere in a noiseless periodic
record. Assume membership in one of the two classes. The
[window detector](phase_calibration.py) needs **2B−1 + 5000e** ticks.
For each width w from 5000e+1 through 5000e+B, check windows beginning
at offsets 0 through B−1. Declare the alternative if some width has
every observed mean strictly below 0.249.

* Under the null, at each width at least one clean window has mean at
  least 0.250, by averaging the first period of starting offsets.
* Under the alternative the B consecutive widths contain a multiple
  of the true period. At that width every clean mean is at most 0.248.
* The score sum can change by at most 5e, strictly less than 0.001w.
  [Lean](PhaseRectangle.lean) checks the large-window witness and both
  threshold implications. The multiple-of-period step and correspondence
  with the Python implementation are argued here.

The coefficient of e cannot be reduced uniformly. For B = 5000 repeat
the 1,000-tick alternative word A five times per period. Change two
zeros to fives for the null, raising its total from 1240 to 1250.
Across e periods, alter one of the two differing positions per period
on each side to make identical records with e substitutions per side.
Thus 5000e ticks cannot guarantee zero error. This matches the leading
cost in e for fixed B = 5000, without establishing the optimal additive
term. This model allows substitutions only, with no lost ticks or drift.

### What an observer can add

[ObserverCoupling.lean](ObserverCoupling.lean) separates three experiments.

1. **Change the record.** Two three-tick records contain two identical
   replies and one silence each. Erasing the empty tick makes them equal.
   Keeping its position distinguishes them. An observed nonresponse
   requires a known opportunity and working recorder. An unlogged
   opportunity or missing sample does not establish silence.
2. **Change the interaction.** A public bit alternates while a hidden
   bit either stays fixed or flips. With no drive the visible histories
   agree forever at equal initial public bits. A driven step also XORs
   the current hidden bit into the public update. Two driven steps cancel
   the unknown starting bit and expose the mode through the change in the
   public bit. Each step has an inverse. This measures a difference in
   response to an intervention, without reconstructing the whole state.
3. **Change only the observer.** If a relation preserves readings and
   survives every permitted common action, the same adaptive observer
   starting in the same memory state produces equal transcripts and
   final memories on related states for every finite duration. Random
   coins can be fixed as part of initial memory. This sufficient condition
   for indistinguishability is stronger than agreement on passive trials.

For an alignment evaluation, record which facts were available and which
were requested. Vary the request while holding the evidence fixed. Measure
which omissions persist, controlling for brevity and unavailable context.
This can reveal a behavioral difference. Intent requires separate evidence.

### Fixed irrational rotation with unrestricted readouts

Here is a paper extension of the cycle game. Keep the same known irrational
rotation α and a uniform starting phase on the unit circle. Allow unknown
piecewise constant readouts with finitely many intervals and no common
bound on their number. The alternative uses the 1,000 equal arcs of word
A above. For k a multiple of 1,000 overwrite its output with five on
{ x : frac(kx) < 1/2376 }. Each arc loses exactly that fraction, so the
null mean is (2375 × 0.248 + 5)/2376 = 0.25.

For fixed horizon h let f(x) be the alternative probability of declaring
by h at phase x. It is constant between the finitely many shifted arc
boundaries. Choose increasing such k with δ = distance(kα, integers)
tending to zero by pigeonholing multiples of 1000α. On each cell of width
1/k keep the phases with frac(kx) in [1/2376+hδ, 1−hδ). For large k these
phases avoid every overwrite for h ticks, in either drift direction.
Each cell retains fraction 2375/2376−2hδ. At most 1000h cells have an
interior boundary of f. Discarding them costs at most 1000h/k in the
integral because 0 ≤ f ≤ 1. Hence the null rejection probability is at
least (2375/2376−2hδ) times the alternative probability minus 1000h/k.
Taking k to infinity and then h to infinity gives the same 594/11875
ceiling. The one-tick rule attains it. Complexity here resides in the
unknown readout even though every hidden trajectory has the same dynamics.

### When following up changes the answer

[ObserverInterview.lean](ObserverInterview.lean) treats silence as an
observed outcome at a known opportunity. Two examples separate the cost
of asking from the possibility of learning.

**Repeatable questions.** A hidden integer x lies in 0 through N−1.
Prompt t produces a reply if x ≥ t and silence otherwise. Two adjacent
values x and x+1 give identical records on exactly the fixed schedules
omitting x+1. Thus every separating schedule needs N−1 prompts, and
asking every threshold works. Adaptive bisection takes ceiling(log₂ N)
in the worst case. No binary decision tree of depth d has more than
2^d leaves. Lean checks the adjacent-pair equivalence and bisection on
intervals of size 2^d. For N = 1,024 the costs are 1,023 and 10.

**One opportunity.** Observe a fair context bit. One action matching it
reveals an independent fair hidden bit. The other action produces silence
and the trial ends. A fixed action chosen before seeing context gives
best accuracy 1/2 + (1/2)(1/2) = 3/4 even if the final decoder sees
the context. Choosing the action after seeing context gives accuracy one.
Lean checks the collision and successful readout. Here silence tells us
the channel closed and conveys nothing about the hidden bit.

In the second example the observation guides the choice of action.
Both policies can use the same final record format. The advantage comes
from which records can be generated. Neither example models clinical
judgment or supplies a test for deceptive intent.
