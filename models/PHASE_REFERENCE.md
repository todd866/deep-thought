# The reference clock can mimic a finite substrate

The [three-reading comparison](PHASE_SPARSE.md) changes two ingredients at once. At width four the intrinsic three-state clock scored 5/6 and the binned continuous clock scored 1/2. Their drift laws differed as well. Crossing the factors gives the following direction accuracies.

| Latent dynamics | Uniform slope on thirds of a turn | Uniform slope on the circle |
|---|---:|---:|
| Three-state | 5/6 | 61/120 |
| Continuous | 7/12 | 1/2 |

The strongest conclusion comes from an intervention. Before any intervention, a suitable mixture of slopes on a continuous clock **reproduces both complete observed triple laws** of the finite clock with continuous drift. Randomizing the last sensor separates those two explanations under the assumptions below.

## Protocol

Use width $k\ge4$ with $k=1\bmod3$. The uniform initial phases evolve by the additive recurrence with zero dynamical offset. In the finite case each phase is in $\{0,1/3,2/3\}$, with arithmetic modulo one. Otherwise use continuous turns. Read at ticks $0,k,k+1$. Add $A+tB$ before applying the same three-bin sensor $z\mapsto\lfloor3(z\bmod1)\rfloor$ at each tick. Draw the reference once per run, independently of the initial state. The table uses a uniform phase offset from the same group as the slope.

Call the three symbols $U,V,W$ and compute $R=U+W-2V\bmod3$. The first two underlying forward phases are independent uniform and the third equals twice the second minus the first. Thus $U,V$ are uniform independent even conditional on the reference and fractional bin positions, and $R$ determines $W$ given them. In reverse, the underlying triple is $(2x_k-x_0,x_1,x_0)$. It is independent uniform in both groups since doubling is onto in each. Every reverse symbol triple therefore has probability $1/27$. Direction accuracy with equal priors is half the sum of the larger forward and reverse masses at each residue.

## How the alias arises

Use bin units. For independent uniform $u,v\in[0,1)$ let $T(s)$ be the distribution modulo three of $\lfloor 2v-u+s\rfloor$. A continuous clock conditional on the slope has law $T(3(1-k)B)$. Geometry of the unit square gives $T(0)=(1/2,1/4,1/4)$. Uniform continuous slope gives uniform residue. Slopes on thirds give $T(0)$. The finite clock with slopes on thirds always gives residue zero.

Write $D$ for the uniform residue law and $M(p,L)=(1-p)D+pL$. For a finite clock with continuous uniform offset and slope, the residue law is

$$M\left(\frac{2}{k(k+1)},T(0)\right).$$

Here is the count. Let $a,b$ be the fractional parts of $3A,3B$. Integer parts cancel from the residue because $3\mid(k-1)$. Set $v=\{a+kb\}$. Conditional on independent uniform $a,v$, the $k$ possible integers $i=\lfloor a+kb\rfloor$ run consecutively from $i_0=\lceil a-v\rceil$, equally likely. The residue is $-i+\mathbf1_{i\ge h}$ with $h=\lceil k+a-(k+1)v\rceil$, since the final fractional advance is $v+b$. Here $i_0\le h\le i_0+k$.

Before incrementing the tail, the $k$ residues have one extra occurrence of $-i_0$ beyond balanced triples. Incrementing replaces the tail's last residue, also $-i_0$ modulo three, by $1-h$. This count holds for an empty tail too. The new extra residue equals $\lfloor(k+1)v-a\rfloor$ modulo three. The interval for $(k+1)v$ consists of $k-1$ units giving uniform residues and two more giving $T(0)$. Mixing twice yields the stated weight.

Consequently a continuous clock using a slope on thirds with probability $2/[k(k+1)]$ and a continuous uniform slope otherwise gives the very same unperturbed observations. At width four the mixing weight is 1/10. Scores, marginal frequencies and the whole joint distribution all agree.

## A randomized intervention

On **forward** runs choose $J$ uniformly from $0,\ldots,k-1$ independently of the state and reference. Advance only the last sensor by $J/k$ turns before binning. Pool across settings and measure $\Pr(R=0)$. This is a match rate, distinct from direction accuracy.

* For a finite clock with continuous uniform reference, the probability stays at $1/3+1/[3k(k+1)]$. Adding $J/k$ to the slope would leave the first two readings unchanged and produce precisely this shift at the last tick. Uniform slope is invariant under the addition.
* For a continuous clock with **any independent affine reference law**, the probability is at most $1/3+1/(6k^3)$. The law must be independent of the intervention and initial phase vector. No accuracy guarantee is made for drift chosen in response to the sensor.

To see the bound, condition on the reference and write $s=3(1-k)B$. Split $u=(a+u')/k$, $v=(b+v')/k$ with independent uniform integer branches $a,b$ from zero to $k-1$ and uniform fractional remainders. Put $n=2b-a+\lfloor2v'-u'+ks\rfloor$. The residue after intervention is $\lfloor(n+3J)/k\rfloor\bmod3$. Modulo $3k$, the arguments visit every integer congruent to $n$ modulo three. In the three successive intervals of length $k$ there is one extra hit in interval $n\bmod3$. Averaging over $J$ therefore retains weight $1/k$ on that residue. Each of $2b$ and $-a$ likewise retains weight $1/k$ at zero above a uniform mixture. The result is $M(1/k^3,T(ks))$. Every atom of $T$ is at most 1/2 since at fixed $u'$ a uniform interval of length two covers at most one unit of a specified residue. The upper bound is attained at zero slope.

At width four the predictions are **35%** and **at most 33.59375%**. For a conservative design use a fixed midpoint threshold and 30,298 independent forward runs. The [one-sided bound](CAP.md) gives error at most $\exp(-2n(9/1280)^2)<0.05$ under either specified hypothesis. This is a sufficient count, without optimizing the test. No laboratory data were used. Other state laws, sensor errors and shared noise can change the result.

[Calculator](phase_reference.py) · [Tests](test_phase_reference.py) · [Lean checks](PhaseReference.lean). Exact polygon areas check the alias and the randomized settings. Lean checks the shift identity, interval counts and scalar bounds. The probability reductions are hand arguments.

[A different set of harmonics](PHASE_CLOSURE.md) cancels the affine reference before quantization. It needs coordinated settings and explicit control of correlations in the initial state. The 16-trial design there is for a different measurement protocol.
