# Independent phases in nested radii

For n linear readings that can reproduce every binary word, **k + 1 extra
channels suffice to hide k independent circular phases**. The construction
is continuous, injective and strictly positive on the phase states. Every
one of the n readings stays exactly one. Independent rotations act
reversibly on the encoded states.

If each phase's cosine and sine must be recovered from the activations by
fixed weighted sums plus offsets, **at least 2k extra channels are
necessary**. This remains true for binary approximation error strictly
below 1/2 per entry. It constrains decoding. It does not establish a
lower bound of 2k for linear evolution alone.

## Where the saving comes from

Start with a single zero coordinate. Given the earlier encoding (a, rest),
introduce a phase z on the unit circle by replacing a with the real and
imaginary parts of (2+a)z/3. Every coordinate stays in [−1,1]. The radius
is between 1/3 and 1, so it recovers a and the direction recovers z.
Recursion adds one coordinate per phase. Recovering a radius uses a
nonlinear operation.

Shift each of the d = k + 1 coordinates up by two. Each contributes to
every reading with weight 1/(6(d+1)). Their combined contribution is
less than half. Each ordinary channel supplies the remainder. The same
readout produces ordinary binary words by setting the extra channels to
zero and using the ordinary channels directly.

For the lower bound, the n original rows are independent by the sign
test from [phase capacity](PHASE_CAPACITY.md). A relation involving
the additional decoder rows must hold as each phase varies separately.
Comparing opposite points on the real and imaginary axes forces both
coefficients of that phase to vanish.

## The price in precision

In this particular encoding, hold the outer phases at 1 and flip the
innermost phase from 1 to −1. The resulting encodings differ in a single
coordinate by 4/3ᵏ. The first step gives 4/3 and each outer layer divides
the difference by three. This concerns the encoded coordinates before
compensation. Exact recoverability can coexist with extreme sensitivity
to noise. This example gives no universal precision bound for other encoders.

[Lean proofs](TorusEncoding.lean) · [Rational checks](test_torus_encoding.py).
The precision example is a paper calculation checked through k = 20.
The tests also round-trip 1,364 phase tuples through k = 5.
Run `sh atlas/check-torus-encoding.sh` and
`sh atlas/check-tests.sh -p test_torus_encoding.py`.
