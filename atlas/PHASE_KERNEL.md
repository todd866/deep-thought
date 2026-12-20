# How many phases can reverse without changing any linear reading?

Represent n independent phases by their cosine and sine coordinates.
For **every** choice of m real linear readings there are two
configurations with exactly the same readings and at least

    k = max(0, n − floor(m/2))

simultaneous half-turns. Other phases may also change. The two
configurations depend on the readout. The guarantee is sharp because
measuring both coordinates of floor(m/2) phases protects those phases
from any change. An unused coordinate may be set to zero.

For n = 1,024 and m = 1,025 the guaranteed count is 512. The
[balanced nonlinear encoder](BALANCED_TORUS.md) distinguishes every
configuration at that same coordinate count. This quantifies the
difference between a linear mixture of the original harmonics and
a nonlinear representation.

## Distance from an affine approximation

The colliding pair has Euclidean chord distance at least 2√k.
Suppose F never shrinks chord distances below a fraction a of their
original size. Every affine approximation to F then incurs Euclidean
error at least a√k somewhere. Indeed, the affine prediction is identical
at both endpoints while the true records are at least 2a√k apart.
This statement requires a uniform lower scale. Injectivity alone
does not specify one.

## How the proof works

Take a kernel vector in the product of closed unit discs that touches
as many boundary circles as possible. If it touches s circles, freezing
those coordinates imposes at most 2s additional real constraints.
When m + 2s < 2n a nonzero kernel direction still remains. Move in
that direction until another coordinate reaches the boundary, keeping
the old contacts fixed. That contradicts maximality.

The [chord construction](PhaseRank.lean) represents twice each complex
coordinate as the difference of two unit phases. Boundary contacts
become antipodal pairs. Linearity makes the two full readings equal.

[Lean](PhaseKernel.lean) proves existence, sharpness, chord separation
and the approximation bound. The result concerns simultaneous static
readings. Time series, extra harmonics and nonlinear interactions can
supply additional distinctions.

Run `sh atlas/check-phase-kernel.sh` and
`sh atlas/check-tests.sh -p test_phase_kernel.py`.
