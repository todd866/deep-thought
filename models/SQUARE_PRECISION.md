# When private play requires disconnected phase support

A fixed shift of a uniform phase leaves it uniform. A shift chosen as a function of the phase can move probability across a measurement boundary. That distinction changes what a reversible oscillator can guarantee.

Use the [one-way binary game](SQUARE_REUSE.md#conditions) for $n\ge1$ rounds. Let the only common randomness be a phase vector $X$ in the $d$-torus with law $\mu$, independent of all questions. The distance is the maximum of the circular distances in turns. Both players receive the same perturbed initialization $T(X)$, or any identical deterministic readings derived from it. They never see the unperturbed state separately. The strategy is fixed across perturbations and has measurable response probabilities. Allow every measurable map $T$ moving each point by at most $\delta>0$, chosen before the questions. Require both perfect play and exact privacy of the entire message word for **every** such map. Independent private coins and arbitrary memory remain available.

**The support of the preparation must have at least $2^n$ connected components.** A connected phase distribution fails even if the players have unrestricted access to the perturbed phases. For $n=bd$ the sharp error threshold over all preparations is

$$\delta < 2^{-b-1}\ \text{turns}.$$

A causal reader with one adjustable semicircle test per rotor per tick attains the full open range. The impossibility proof already applies to a single initial displacement. The construction tolerates fresh errors at successive readings.

## Local perturbations force identical message laws

For a supplied phase $y$, row string $x$ and message word $w$, let $P_y(w\mid x)$ be the probability over private coins. Call this matrix the message channel at $y$. Any point that can receive positive probability by an allowed perturbation must permit perfect play. Otherwise that perturbation gives positive probability of failure. At each such point the [binary forcing argument](SQUARE_REUSE.md#one-fresh-bit-per-round-is-necessary-and-sufficient) gives $\max_x P_y(w\mid x)=1$ for every $w$. It uses the parity obstruction, causal play and the absence of feedback from Bob.

Suppose a positive-mass measurable set $E$ can be sent wholly to either $y$ or $z$. Compare two perturbations doing exactly this on $E$ and leaving everything else fixed. For each perturbation the unconditional word probabilities are independent of the row string. Subtract and divide by $\mu(E)$. Thus $P_y(w\mid x)-P_z(w\mid x)$ is constant in $x$. Both maxima are one, so the constant is zero. The two channels coincide.

For two support points at distance strictly below $2\delta$, choose a midpoint. A sufficiently small neighborhood of either endpoint has positive mass and can be sent either to that endpoint or to the midpoint. Applying the preceding argument twice identifies the endpoint channels. For two atoms the same conclusion holds even at equality by moving singleton sets.

Consequently the channel is locally constant on the support. Different channel classes are separated by at least $2\delta$ and there are finitely many by compactness. Each connected component lies within a single class. A class of mass $p$ can force each word on some input chosen for that word. Privacy under the identity perturbation gives the same marginal word law for every input, so every word has probability at least $p$. Summing yields $p\le2^{-n}$. This proves the component bound. Components alone are insufficient if masses are unbalanced or distances too small.

## Packing and the equality case

For $0<\delta<1/2$ choose one representative per channel class. Their open radius-$\delta$ balls are disjoint and have normalized volume $(2\delta)^d$ each. Thus $2^n(2\delta)^d\le1$. A radius of half a turn or more lets the perturbation collapse the entire torus.

Equality in the volume bound is impossible. The representative balls already fill the torus up to measure zero. Another point of a represented class would have an open ball disjoint from all other classes' balls and differing from its own representative's ball by positive volume. This contradicts saturation. Hence every class would be one atom. Two atoms in different classes cannot be exactly $2\delta$ apart by the midpoint argument. The finite set would therefore admit slightly larger disjoint balls, again impossible.

When $n$ does not divide evenly across rotors, this is a necessary volume bound. We make no general sharpness claim in that case.

## Attaining the bound when $n=bd$

Independently prepare each phase at a uniform midpoint of $2^b$ equal cells. Rotate by known increments. At each sample move the reference by the known drift and bisect the current candidate interval with a semicircle boundary. The opposite boundary lies outside the interval interior. The first cut divides the whole circle into halves. Subsequent branch choices use only earlier observed bits.

Each boundary lies on the original grid in initial phase coordinates. Errors strictly below $2^{-b-1}$ preserve the first decision and inductively all later decisions. After $j$ samples each rotor has released $j$ fair bits up to $j=b$. Read each batch into a buffer and consume one bit per round using the [private pad plan](SQUARE_REUSE.md). This needs no warm-up. For two rotors and eight rounds the threshold is $1/32$ turn. The [single-switch design](SQUARE_RETUNE.md) also reaches it with fewer adaptive decisions.

## Control and interpretation

For one uniform phase use its upper-half indicator as the pad bit. A common fixed translation preserves privacy. Instead add $e$ only on $[1/2-e,1/2)$, where $0<e<1/2$. The bit now has probability $1/2+e$ of being one. The probabilities of sending one on rows zero and one differ by $2e$. Play remains perfect while privacy fails.

[Exact tests](test_square_precision.py) exercise the [reader](square_precision.py), the perturbation control, contact of closed error balls and every eight-bit pad label. The general obstruction is a written proof. It concerns worst-case state-dependent errors. It does not rule out full-support phase sources under fixed calibration offsets, nor does it establish physical quantization. A continuous preparation map applied to a connected source support cannot create the required disconnected support without changing these assumptions.

[Smooth reversible perturbations](SQUARE_TRANSPORT.md) already break exact privacy for a uniform phase. In one round the sharp worst row contrast is half the permitted density deviation. A third phase role halves the two-role leakage.
