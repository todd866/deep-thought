# Positive phase readout with fresh private randomness

In the [every-history experiment](UNIFORM_HISTORY.md), allow a fresh
independent random draw at each scalar update. Only the register
survives. The history is fixed independently of the draws, and each
channel's contrast is averaged over the draws and the final test angle.
The transition probabilities may depend on the current input with
arbitrary real precision. We count register states, excluding the cost
of generating randomness and evaluating the probabilities.

For any finite m ≥ 1 and d ≥ 1, the minimum peak width supporting
**some strictly positive uniform contrast on every channel is 2d+1**.
The contrast may depend on m and d. The construction below attains
a fraction [4(2d+1)]^(−dm) of ideal contrast. This is no guarantee of
useful precision as the horizon grows.

## Why every direction matters

For each terminal state s, the normalised score as a function of the
true phase Uⱼ is a sinusoid vₛⱼ · (cos Uⱼ, sin Uⱼ), by expanding the
cosine against the test-angle decoder and dividing by 2/π. Stack the
coefficient pairs to obtain vₛ in dimension n = 2d.

Take any nonzero linear functional with coefficient pairs aⱼ. Choose
the final true phase in each nonzero pair's direction. All combinations
are possible, even in one round. The expected vector over terminal
states has strictly positive dot product with a, since each nonzero
pair contributes a positive score times its length. Reversing those
directions gives a negative dot product for another distribution.
Consequently the functional takes different values on two states.
The decoder vectors affinely span dimension n, requiring n+1 states.

## How a single index achieves it

Use the n coordinate vectors and the all-minus-one vector as vertices,
pairing coordinates as complex numbers. Start at the latter vertex.
On input θ for channel j rotate its pair by θ, leave the other pairs
unchanged, and scale everything by γ = 1/[4(n+1)]. Call the result x.
Every coordinate has magnitude at most √2 γ ≤ 1/[2(n+1)]. Draw the
next index with probabilities

    p = (1−Σᵢ xᵢ)/(n+1)      for the all-minus-one vertex,
    qᵢ = p+xᵢ                for coordinate vertex i.

These are nonnegative, sum to one, and give conditional mean x. By
linearity the mean pair for j after dm updates is
(−1−i) γ^(dm) exp(iUⱼ). Use decoder coefficients vₛⱼ given by the
vertex pair divided by (−1−i). Their lengths are at most one.
For v = r exp(iφ), answer +1 on the test arc centred at −φ with
half-width arcsin r, and −1 elsewhere. Direct integration gives
normalised score r cos(U−φ), including zero for the constant decoder.
Thus every fixed history has the asserted expected contrast.

For example, two channels require exactly five states for some positive
contrast. On a single run the index reveals very little. The distribution
over repeated runs carries the mean, without being stored by the reader.

## Prescribed accuracy

For a more useful guarantee on one phase, take w ≥ 3 cyclic grid points.
An input is flanked by vertices at offsets −a and b, a+b = 2π/w.
Choose the upper vertex with probability sin a/(sin a + sin b).
Relative to the true input the expected phasor is real and at least
cos(π/w), by projecting onto the chord normal. Sum indices modulo w.
Independence gives contrast at least cos(π/w)^m for every fixed input.
Thus three states suffice at fraction 2^(−m), while a target 1−e
is met with w ≥ max(3, π√(m/(2e))) by the cosine and Bernoulli bounds.

The [two-channel rates](RARE_READOUT.md) also hold under this guarantee.
Replace arc selection by a private draw at the first update, retaining
the branch in the state. Apply the chord rule independently in the
active grids. Their existing sizes suffice. Conversely average the
guarantee over uniform inputs. The backward decoder recursion averages
over the update draw as well. At each fixed next state the angle bound
is unchanged, and the union over possible next states still covers
the selected score. Thus the same lower proofs apply. This would fail
as an argument for persistent hidden randomness outside the register.

[Lean](PrivatePhase.lean) checks the affine dimension implication,
simplex probabilities and chord inequality. The decoding integrals and
probability arguments remain analytic. [Tests](test_private_phase.py)
propagate entire transition laws from [the implementation](private_phase.py)
on small input families. They do not estimate tiny means by sampling.

[A ternary tree](TREE_PHASE.md) improves the guaranteed contrast at the
same minimum width, with polynomial dependence on d for fixed m.

For clarity, random initialisation independent of future inputs gives
a convex combination of initial decoder vectors. The weighted projected
score cannot exceed the largest weighted sum of moduli at a starting
state. At intermediate steps a mixture likewise cannot exceed the
maximum fixed-candidate score for that angle vector. At the terminal
step random signs have conditional mean in [−1,1], so the absolute
cosine integral still bounds each normalised modulus by one. These
are the initial, transition and terminal bounds used by the marginal,
integer, shortfall and weighted arguments. The guarantee averages over
t and need not hold at an individual test angle. Rational grid budgets
certify the analytic loss allowance, assuming exact sampling. They do
not certify floating-point sine probabilities.
