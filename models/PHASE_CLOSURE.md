# A three-symbol test that cancels reference drift

Keep the [width-four comparison](PHASE_REFERENCE.md) and forward ticks 0, 4, 5. Change the sensors before binning. The new match probability is **3/4** under the three-state hypothesis and **1/3** under independent uniform continuous initialization. Arbitrary affine drift cancels in each run. These predictions concern the preparation and dynamics together. A continuous register can pass the finite test under a different preparation.

## Protocol and costs

1. Read phases $y_0,y_4,y_5$ in turns, including the reference offset and slope. Use signed harmonics $1,-5,4$ respectively. All operations on phases are modulo one.
2. Before each trial draw two independent uniform turns $p,q$, independently of the trajectory. Add $p,q,-p-q$ to the three harmonic outputs. These shifts are coordinated sensor settings. No reading is used to configure another sensor.
3. Record each shifted phase as the nearest third of a turn, labeled 0, 1 or 2. The rule is $\lfloor 3u+1/2\rfloor\bmod3$. Score a match if the three labels sum to zero modulo three.

This spends higher harmonics and shared random settings to retain a three-symbol record. It requires access to phases before quantization. It cannot be applied retrospectively to an existing three-bin log. The predictions assume exact calibration and ideal continuous random settings.

## Which quantity is measured?

Write $x_{i+k}=d+\sum_{j<k}x_{i+j}$ for the true phases and $y_t=x_t+A+tB$. Subtracting consecutive recurrences gives $x_{i+k+1}=2x_{i+k}-x_i$. The coefficients of the following sum annihilate both a constant and a linear trend. With $m=k-1$,

$$D_i=y_i-(k+1)y_{i+k}+k y_{i+k+1}=m(x_{i+k}-x_i).$$

The cancellation holds even when the reference is correlated with the trajectory. There is no invisible choice of units. If integer weights on those ticks cancel every offset and slope then $a+b+c=0$ and $kb+(k+1)c=0$. Coprimality forces an integer multiple of $(1,-(k+1),k)$.

At $k=4$ the three-state clock has $D_i=0$ for every start. Under independent uniform initial turns, $x_k-x_0$ is a translation of the sum of $k-1$ independent uniform turns. Thus $D_0$ is uniform. The comparison assumes the same recurrence and known forward order. It does not estimate direction.

## Probability of a match

Conditional on the unshifted readings, the first two shifted phases are independent uniform turns. The third is their negative sum plus $D_i$. In units of one bin the first two rounding errors are independent uniform on $[-1/2,1/2]$. Their sum has triangular density $1-|t|$ on $[-1,1]$. Put $r=3\,\mathrm{dist}(D_i,\mathbb Z)$. Integrating over a unit interval centered at $r$ gives

$$K(D_i)=\begin{cases}
3/4-r^2 & 0\le r\le1/2,\\
(3/2-r)^2/2 & 1/2\le r\le3/2.
\end{cases}$$

In particular $K(0)=3/4$. A uniform $D_i$ gives three independent uniform symbols and match probability $1/3$. A small error in the weighted sum costs nine times its squared size in turns for errors up to one sixth of a turn. This concerns the combined error after multiplication by the harmonics.

For **16 independent forward trials**, call nine or more matches evidence for the finite hypothesis under this two-model rule. Exact binomial tails give false finite probability $238969/4782969$ (4.996%) and false continuous probability $116522275/4294967296$ (2.713%). Sixteen is the first count meeting 5% for both errors among deterministic count thresholds. These are theoretical error rates under two precise hypotheses. Drift curvature, nonuniform starts, sensor error or another recurrence require separate analysis.

## What can fool the test?

For $k=4,d=0$, initialize the continuous register at $(a,b,c,-b-c)$ for independent uniform $a,b,c$. Every individual phase is uniform, but $x_4=a$, so $D_0=0$ always. Repeating that preparation fools the first test indefinitely. A second start tick sees $D_1=3(a-b)$, which is uniform. This is a reason to vary the start tick within the same trajectory.

A stronger statement uses exact phase sums before binning. Suppose $D_i=0$ at each start $0\le i<k$. Then $m x_{i+k}=m x_i$. The sliding recurrence gives $m x_{i+k+1}=m x_{i+k}$ at each step. Consequently all scaled phases are equal to $m x_0$ and remain equal forever. Substitution into the first recurrence forces

$$m^2 x_0=-m d.$$

Conversely, this equation and $m x_i=m x_0$ for the initial register imply the same equality for all future ticks by the recurrence. For fixed $d$, there are $m^2$ choices of $x_0$ and $m$ choices for each remaining entry. Exactly $m^{k+1}$ initial words pass. The update is invertible on that finite set, so every such orbit is periodic. At width four and zero offset the set consists of three translated copies of the 81 three-state starts, giving 243 possibilities. The number counts compatible initial words. It does not establish the discreteness of the ambient space.

The affine map from the $k$ initial phases to $(D_0,\ldots,D_{k-1})$ has finite kernel of that size for its linear part. Its integer matrix must therefore have full rank (a real null direction would yield infinitely many kernel points). It maps the torus onto itself, carrying uniform measure to uniform measure. Thus **the first $k$ exact sums are jointly independent uniform** under the continuous hypothesis despite overlap in their input phases. With independent new shifts for every triple, four independent width-four preparations, each measured at four consecutive starts, also give the 16-trial binomial laws. This requires separate sensor settings at shared ticks and non-disturbing readout. Beyond that horizon independence has not been assumed.

## Checks

[PhaseClosure](PhaseClosure.lean) verifies affine cancellation, the measured identity, the zero criterion and cancellation of the sensor shifts. [PhaseLock](PhaseLock.lean) checks propagation from one register width of zeros and the necessary constraint on the first phase. [Exact calculations](phase_closure.py) and [tests](test_phase_closure.py) cover the rounding areas, threshold errors, correlated control, finite kernels through width four and determinants through width fifteen. Counting, measure and probability arguments above remain analytical. No physical experiment was run.

[Stability and search bias](PHASE_BASIN.md) distinguish finite code orbits, exceptional starts that approach them, and long apparent locks that arise even under uniform initialization.
