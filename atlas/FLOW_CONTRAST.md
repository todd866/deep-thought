# A signed third moment from two binary return experiments

Take a finite ensemble of longitudinal velocity increments u at a fixed
separation r with weights p and |u| ≤ L, L > 0. Hold L fixed across
controls. Given the same increment, prepare three independent sign
registers with positive probability (1+u/L)/2 each. The product has
conditional expectation (u/L)³. A binary pointer records that product.
The positive mass q therefore satisfies 2q−1 = E[u³]/L³.

For the coherent interpretation, retain orthogonal labels for the
source and all three signs. Prepare branches with squared amplitudes
equal to their joint probabilities and write the product into a blank
pointer reversibly. Dephase only the pointer, undo the preparation and
test for the initial state. As in the physics project's SpineCoherent
output_echo construction, the return sums the weights of pairs agreeing
on the pointer. FlowContrast.collision verifies this last scalar identity
for arbitrary finite branch weights. This file does not formalise a
quantum circuit or require coherent fluid motion.

The direct return q²+(1−q)² is unchanged if all increments reverse.
Repeat with a separate, orthogonally tagged reference branch of weight
one half. In one preparation that branch always writes positive. In the
other it always writes negative. Dephase the product pointer alone.
The two returns are echo((q+1)/2) and echo(q/2). Their difference is

    C = q − 1/2 = E[u³] / (2 L³).

If the [Kolmogorov four-fifths relation](https://arxiv.org/pdf/nlin/0302045#page=2)
applies at r, this becomes C = −2 ε r / (5 L³). The law is an input.
Finite samples, anisotropy, finite Reynolds number and clipping can
invalidate the substitution. For an unbounded ensemble a fixed cap
measures a clipped moment. Two return errors of at most δ each give
moment error at most 4 L³ δ, so raising L has a sensitivity cost.

## Control that distinguishes shared fluctuations from the mean

Resample the increment independently for each sign, keeping each sign's
marginal law unchanged. The same expression now returns (E[u])³/(2 L³).
For u = −1 with probability 1/3 and +1/2 otherwise, L = 1, the mean is
zero. Shared draws give C = −1/8 and reversed increments give +1/8.
Both raw returns equal 17/32. Independent draws give C = 0 in either case.
The same test works classically by counting products or collisions. There
is no inferred quantum advantage or evidence of entanglement in a fluid.
This concerns longitudinal increments, distinct from the response labels
in SpineSignal. An empirical test would need matched increment data.

Run atlas/check-flow-contrast.sh for twelve Lean theorems and the axiom
audit. Run python3 -B atlas/check_flow_contrast.py for exact branch checks.

For a smooth shear that matches the ratio at a single separation without
nonlinear energy transfer, see [the shear control](FLOW_SHEAR.md).
