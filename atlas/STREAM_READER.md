# A long transcript can fit through a small reversible register

Use [equal prior odds](VARIABLE_READER.md) of densities 1 ± f(u), with u
the sum of n ≥ 2 angles modulo 2π. The unconditional input is independent
uniform. A deterministic reader visits each coordinate once in fixed order.
It has at most W states between coordinates, no other history, an arbitrary
measurable update at each visit and a final sign. It may inspect the current
angle with unlimited precision. The contrast of g is E[f g].

## Exact memory law for f(u) = cos u

    best contrast = (2/π) sinc(π/W)^(n−1),   sinc(x) = sin(x)/x.

For each of the first n−1 steps, form a complex matrix with entry (s,t)
equal to the integral of exp(iθ) over the set of angles sending s to t,
using normalised Haar measure. For a row with cell masses pⱼ, rotating
each integral to the real axis and filling a centred arc first gives

    sum of absolute entries ≤ Σ sin(πpⱼ)/π ≤ W sin(π/W)/π.

Pad with empty cells and use concavity on [0,π]. At the last step the
integral of exp(iθ) times any sign has magnitude at most 2/π by rotating
and integrating |cos|. Independence and iterated integration express the
contrast as the real part of the initial component of the product of the
matrices with this final vector. Each row contracts its supremum norm by
at most the displayed factor. Independent random coins cannot improve the
bound, by averaging deterministic protocols.

To attain equality, partition each of the first n−1 circles into W equal
bins centred at multiples of 2π/W. Add bin indices modulo W. At the last
angle report the cosine sign of that angle plus the stored centre sum.
The independent rounding errors have first Fourier moment sinc(π/W)
each. Integrating them out and averaging the absolute cosine of the
remaining uniform angle gives equality. For W = 1 the contrast is zero.

For fixed 0 < δ < 2/π the minimum width divided by √n tends to

    π / √(6 log((2/π)/δ)),

where log is natural. This follows by expanding log sinc x at zero and
using monotonicity. At n = 64 and δ = 0.602879, width 43 reaches only
0.601915 while 44 reaches 0.603433. The 44-state claim is specific to
the cosine signal.

## General fixed phase-sum signals

For any fixed bounded measurable mean-zero f, target δ strictly between
zero and E|f|, the required width is Θ(√n). Every nonzero integer harmonic
has the same row bound by circle wrapping. Approximate f in L¹ within δ/2
by a fixed mean-zero trigonometric polynomial. The sum of absolute
coefficients times (2/π) sinc(π/W)^(n−1) must be at least δ/2. This forces
W = Ω(√n). Conversely approximate f by a continuous polynomial within
(E|f|−δ)/4. For W = C√n rounded up, the sum of bin errors has variance
at most π²/(3C²). Reporting the approximating polynomial's sign at the
estimated sum loses at most twice its L¹ error plus twice its Lipschitz
constant times π/(√3 C). A sufficiently large constant C suffices.

## Three different quantities for one machine

For even W the last grid can start at −π/2, so both cosine decision
boundaries align after every stored shift. Add that last digit as well,
then read the sign from which half of the register is occupied. Each
addition is invertible given its current digit. At W = 64 the same
grid works for the [two-harmonic signal](JOINT_READER.md) and its
contrast is 0.647481 at n = 64. For that specific implementation:

| Quantity | Bits |
|---|---:|
| All 64 six-bit bin labels, if logged | 384 |
| Persistent accumulator | 6 |
| Final sign | 1 |

Under the prior mixture the labels are independent uniform and the
accumulator is uniform after the first digit. Each digit can be added
one binary place at a time by a controlled modular shift. Intermediate
answer bits need not be logged. The schedule supplies the place index.
The [local ledger](RESET_LEDGER.md) charges H(old | new, current bit) = 0
for each such shift, then 6 bits for clearing the register without side
information. This excludes the sensor, control and any saved output.
It is an achievable accounting example, not a minimum reset cost or
thermodynamic measurement. Transcript entropy still applies if all
answers must be reconstructible. The accumulator cannot reconstruct them.

[Lean](PhaseParity.lean) checks the row inequality, iteration and group
recovery under their hypotheses. The integral and optimality proofs are
analytic. [Tests](test_stream_reader.py) exhaust 4,096 two-state transition
choices on a four-cell grid with an optimal last read, integrate bin
protocols and check the reset ledger. [Calculator](stream_reader.py)

[Reset-inclusive cost](STREAM_COST.md) bounds the entropy needed even with uneven use of arbitrarily many states.
