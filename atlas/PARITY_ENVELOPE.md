# One boundary bit can be optimal against arbitrary memory

Consider N independent [noisy parity blocks](PARITY_LEDGER.md), each with
at least three bits and the same known noise e. The machine starts blank,
is deterministic and must answer correctly on every word. At each block
end the decision must be readable from the state. Reading is free and the
machine may keep any state, including the decision. Only the current symbol
is available during each update. Charge H(old | new, symbol) and finally
H(last) for clearing all memory. The schedule is fixed. All logs use base 2.

**Result.** At a particular noise e* between 0.131 and 0.132 the exact
minimum over every finite horizon and unrestricted state sizes is

    N h(1/4) + G(e*) + (N−1) L(e*,3/4).

Here h is binary entropy, G the delayed cost from the single-block note,
and L is defined below. Use delayed erasure on the first block, then carry
just the previous decision between blocks. Each additional block costs
about 1.139050 bits, versus 1.204391 when starting fresh. The answer
itself supplies the next block's random choice. Internal working memory
within a block is separate. This result permits decision retention, unlike
a requirement to clear each output immediately. It prices no physical heat.

## An additive bound

Add H(new) − H(old) to every update charge. The adjustments telescope to
the final reset, and determinism turns each adjusted charge into

    I(new; symbol) − I(old; symbol).

The first bit of the prefix must be recoverable from the new state because
opposite first bits admit the same continuation giving opposite answers.
It is independent of incoming memory, hence contributes one bit. Further
prefix bits contribute nonnegative amounts. Write P for prefix parity,
Y for the penultimate bit, Q = P XOR Y, Z for its noisy copy and D = P AND Y.
The state S after Y determines D by correctness on all continuations.
The last two adjustments together contribute at least

    I(S;Y) + I(D;Z) − I(S;Z).

Here Y is fresh and the final state determines D. The same bound applies
if there are deterministic internal updates without new inputs, whose
adjusted cost is zero. Since H(Y | D) = 3h(1/3)/4 and H(Z | D=0) =
h((2−e)/3), expanding gives a block lower bound

    h(1/4) + 1/2 + (3/4)[h(1/3) − h((2−e)/3) + E F(y,q)].

The expectation is conditional on D = 0. For each such state let y and q
be its posterior probabilities of Y = 1 and Q = 1, respectively. The three
equally likely rejecting pairs 00, 01, 10 give 0 ≤ y ≤ q ≤ 1 and means
1/3 and 2/3. Fresh independent noise gives

    F(y,q) = h(e + (1−2e)q) − h(y).

## Reducing arbitrary memory to one real parameter

For each fixed y, concavity in q allows splitting a posterior between q = y
and q = 1 without increasing the objective, preserving both means. For
y = 1 use the common endpoint. On each edge, average all posteriors into
one by Jensen. The vertical edge has convex cost h(e) − h(y). On the
diagonal write u = e + (1−2e)y. Convexity follows by twice differentiating
and using u(1−u) = e(1−e) + (1−2e)^2 y(1−y), with endpoints by continuity.

The diagonal edge excludes 10 and the vertical edge excludes 00. Only 01
can be shared. Let r be its fraction on the vertical edge. The diagonal
then has weight (2−r)/3 with y = q = (1−r)/(2−r), and the vertical edge
has weight (1+r)/3 with y = r/(1+r). Substitution yields the block floor
h(1/4) + min over 0 ≤ r ≤ 1 of

    L(e,r) = [3h((1+r)/3) + (2−r) h((1−er)/(2−r))
              + (1+r) h(e) − 3h((2−e)/3) − h(r)] / 4.

This is convex in r. Each edge term before simplification is a convex
function of a conditional mean multiplied by its mass, with numerator
and mass affine in r. Convexity follows by mixing with mass-proportional
weights. This relaxation need not be attainable at arbitrary noise.

## Where the optimum is attained

Put a = 1−er and b = 1−r+er. Differentiation gives

    4 ∂L/∂r = log(r/(1−r²)) + e log a + (1−e) log b + h(e).

At r = 3/4 this changes sign between e = 131/1000 and 132/1000 by
[exact rational comparison](parity_envelope.py). It is strictly increasing
there and throughout 0 < e < 1/2. Its derivative in e is
log(a(1−e)/(be)) + r((1−e)/b − e/a)/ln 2, positive since a > b and
1−e > e. The unique zero defines e* ≈ 0.13163461833. Convexity makes
3/4 a global minimiser at e*.

Use the [feedback controller](PARITY_FEEDBACK.md). The complement of the
previous decision is an independent Bernoulli(3/4) bit on this fresh block.
Keep it alongside prefix parity. Each later prefix XOR adds zero adjusted
cost since the previous parity is fair and independent of the new input.
On 01 use the carried bit to select the edge, otherwise use the forced
edge or the accepting state. At Z retain only the decision. Every inequality
is then tight. The first block's adjusted cost includes its outgoing entropy
and therefore has the exact blank-start optimum proved in the single-block
note. G(e*) < 1/2 follows from monotonicity and G(.15) < 1/2.

At e = 1/5 the floor is about 1.208813 and one-decision reuse costs
1.213610. This leaves at most 0.004797 bits per later block to gain.

## Verification scope

[Lean](ReversibleRead.lean) checks the chord and weighted affine-bound
steps given their inequalities, plus earlier controller identities. The
entropy reduction, convexity and optimality argument are analytic.
[Tests](test_parity_envelope.py) certify the sign bracket with integers,
check derivatives numerically and compare 1,827 binary-memory partitions
and weight choices against the bound at noise 1/5.

[Batch construction](PARITY_BATCH.md) attains the lower envelope asymptotically at all fixed noise rates.
