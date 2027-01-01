# How many flow outcomes can one initial shape encode?

Take a smooth, compactly supported, divergence-free velocity field $a$ on $\mathbb R^3$. Run separate experiments with initial velocities $a,2a,3a,4a$. Keep viscosity at one and apply no force.

Under the [pinned ray theorem](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/MathematicalPhysics/NavierStokes/WholeSpace/FirstSingularities.lean#L67-L108), one can choose $a$ so the outcomes are **global, breakdown, global, breakdown**. At the centre both breakdowns can even have the same prescribed positive time and location. The outcomes persist for small solenoidal $H^3$ perturbations of the base field. The events can move.

**Status.** We checked the implications in Lean against the [upstream definitions](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/MathematicalPhysics/NavierStokes/WholeSpace/Formulation.lean). The upstream existence theorem remains an explicit hypothesis here. A subsequent run with --apply linked that hypothesis to the compiled upstream theorem and passed all 13 checks. This does not independently validate the upstream formalisation.

## What a prediction must remember

Choose $n$ distinct positive amplitudes before choosing the field. For **each** binary answer table on those amplitudes, the hypothesis supplies a base field realising it. The field may change with the table. For fixed settings, the $2^n$ tables have pairwise disjoint nonempty neighbourhoods in the solenoidal data. No single radius is promised across experiments of arbitrary size.

Save a summary of the field, discard the field, then let someone ask for the outcome at **one** of the settings. They give the reader the exact index. Two tables that differ at that index cannot share a summary. Thus any fixed reader that always answers correctly on these promised inputs needs

$$
|\text{summary alphabet}| \ge 2^n.
$$

An $n$-bit table suffices if the answers are already known. This counts memory, leaving the work of finding the answers open. It bounds a family of counterfactual experiments. It implies neither infinite alternation on one ray nor independent signals inside one evolving vortex.

A second obstruction concerns a single initial observation. Multiplying by a positive scalar leaves the normalised velocity field unchanged. The ratio $\|a\|_\infty^2/\|a\|_2^2$ and the normalised Fourier energy density are also unchanged since both numerator and denominator scale quadratically. Such readings alone cannot classify all outcomes, even at perfect precision. Adding a fixed bin for the multiplier still fails if any two positive multipliers share a bin. This last restriction concerns bins chosen independently of the base field. It leaves amplitude-aware and trajectory-based prediction open.

## What finite precision costs

Suppose every actual amplitude within a closed relative tolerance $\eta$ of a setting must give its assigned outcome, with $0\le\eta<1$. An adjacent pair $x<y$ with different labels needs disjoint bands. Otherwise the same initial data would give incompatible outcomes. Hence

$$
x(1+\eta)<y(1-\eta),\qquad \eta<\frac{y-x}{y+x}.
$$

For $m\ge2$ alternating settings in a range of ratio $R$, multiplying the inequalities gives

$$
R>\left(\frac{1+\eta}{1-\eta}\right)^{m-1}.
$$

**With 1% tolerance, a twofold range permits at most 35 alternating settings.** For 100 settings in that range, the tolerance must be below about 0.350073%. These are necessary amplitude limits. For viscosity as the control, [the same 35-setting limit is sharp](VISCOSITY_BANDS.md). The argument also applies to a reader facing overlapping measurement errors and required to answer correctly for every allowed error.

There is a direct consequence for the upstream stability neighbourhood. For $f=(1+\delta)a$, the relative $H^3$ distance from $a$ is $|\delta|$. If an open ball of radius $r$ preserves two opposite labels, every smaller relative tolerance than $r/\|a\|_{H^3}$ works along this direction. Taking a limit gives

$$
\frac{r}{\|a\|_{H^3}}\le\frac{y-x}{y+x}.
$$

Equivalently, the two perturbed runs coincide at amplitude $2xy/(x+y)$ if we push the lower setting up and the higher one down by that relative fraction. This explains how local stability and arbitrary finite tables can coexist. As the settings crowd together, the guaranteed relative radius for alternating outcomes must shrink.

## Verification and scope

[Lean source](RayObservation.lean) · [checker](check_ray_observation.py) · [upstream scope](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/docs/388.md) · [another finite observer problem](FINITE_OBSERVER.md)

This standalone check uses the upstream Lean 4.34.1 environment, separate from the Deep Thought root suite. Use an existing checkout of [openai/math at a2bbc6f](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185) with the matching Formulation module and dependencies already compiled. From its Lean project directory run

~~~sh
python3 -B /path/to/deep-thought/atlas/check_ray_observation.py /path/to/openai-math/lean
~~~

The checker pins three source hashes, compares the solution and [comparator](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/ComparatorChallenges/NavierStokesPrescribedBlowup.lean#L254-L267) headers, and checks that the resulting proposition is definitionally equal to **RayLaw**. It never imports the comparator. The default run checks 13 theorems with warnings as errors. Their axiom reports listed only propext, Classical.choice and Quot.sound. Source hashes do not authenticate prebuilt dependencies. The optional --apply mode requires a compiled FirstSingularities module and passed on the pinned build.

- **exclusive**, **centre_in** use maximal existence time and the solenoidal ball definition directly.
- **prescribe**, **shatter**, **disjoint_codes**, **advice**, **four**, **no_threshold**, **no_shape**, **separate_bins** take RayLaw as input.
- **ratio** proves the homogeneous quotient identity. The norm and Fourier examples above are applications by hand.
- **margin** proves separation for a global lower setting and a breakdown upper setting. Interchanging the outcomes uses the same exclusion argument. **span** multiplies supplied adjacent inequalities. The radial application, reverse ordering, measurement interpretation and numerical examples above are written deductions.

The separation argument itself needs only mutually exclusive outcomes. The special contribution of the ray hypothesis is to supply every finite table, even at arbitrarily close distinct positive settings.
