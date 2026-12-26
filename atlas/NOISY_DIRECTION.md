# How reliable must a private direction bit be?

For at least two layers of [balanced writes](BALANCED_RUNS.md), require
the distribution on distinguishable run lists to be exactly uniform.
At each layer boundary a controller retains the labelled snapshot and
may send one message through a prescribed finite noisy channel. The
channel noise is independent of everything before that boundary and
fresh at each use. The next layer may use all received data, arbitrary
computation and fresh coins. Only the channel carries private memory
across the boundary. The run-list observer supplies no feedback.

**A single binary memory cell with independent flip probability q between
zero and one half suffices exactly when q ≤ 1/3.** At equality the noise
itself supplies the required probability of reversal. Lower noise also
works, because the controller can add randomness. Thus noise is useful
here as a source of random choices. It never outperforms a perfect cell
with access to fresh coins.

## A necessary condition even with arbitrary encodings

Let δ be the largest total variation distance between any two channel
output laws for fixed inputs. Randomising either input cannot increase
this maximum by convexity. A randomised binary readout cannot increase
it either, since it averages a function with values in [0,1].

Look at the first two directions. As in [Label Memory](LABEL_MEMORY.md),
when these agree the run list reveals the full middle snapshot x.
Under the desired law the probabilities of (++ at x) and (−− at x)
are both wₓ/3, where w is the snapshot distribution of the independent
label shuffles in the ideal sampler. We do not assume the candidate has
this same snapshot law.

Let uₓ and vₓ be the candidate masses at x with first direction + and −.
Let pₓ and rₓ be their respective conditional probabilities of continuing
in the same direction. The readout sees the same x in each case, so
pₓ+rₓ ≤ 1+δ. Zero mass cells can use arbitrary input mixtures. Then

    4wₓ/3 = (√(uₓpₓ) + √(vₓrₓ))² ≤ (uₓ+vₓ)(1+δ).

Summing gives δ ≥ 1/3. This condition alone is not claimed sufficient
for arbitrary asymmetric channels.

## Symmetric channels attain the threshold

Suppose two inputs and a decoder achieve equal error e in both directions
with 1−2e = δ. Send the previous direction and independently reverse
the decoded sign with probability

    x = (1/3−e)/(1−2e).

When e ≤ 1/3 this gives a valid probability and total reversal probability
e+(1−2e)x = 1/3. Use a fair first direction and independent uniform label
choices. The earlier multiplicity calculation then gives uniform lists.
For a binary flip channel e = q. For an erasure flag with a fair guess
when erased, e is half the erasure probability and up to 2/3 erasures work.

## Exact minimum number of independent cells

For n identical binary cells used once in parallel, the best input pair
is opposite in every coordinate. Equal coordinates add a common independent
factor, and dropping differing coordinates cannot increase total variation.
For opposite words the likelihood comparison is majority decoding, with
a fair tie. It attains δ because the event favouring the first word sums
all positive differences of the two laws. The errors are symmetric.

Thus the least n is exactly the first with

    Pr[Bin(n,q) > n/2] + Pr[Bin(n,q) = n/2]/2 ≤ 1/3.

An even panel with random tie has the preceding odd panel's error, since
dropping one uniformly chosen vote changes the majority only at a tie.
For q < 1/2 the error tends to zero by concentration of the sample mean.

| Flip probability | Minimum cells | Majority error | Extra reversal probability |
|---:|---:|---:|---:|
| 25% | 1 | 0.25000 | 0.16667 |
| 1/3 | 1 | 0.33333 | 0 |
| 35% | 3 | 0.28175 | 0.11817 |
| 40% | 5 | 0.31744 | 0.04353 |
| 45% | 19 | 0.32896 | 0.01277 |
| 49% | 465 | 0.33303 | 0.00090 |
| 50% | No finite number | 0.50000 | Impossible |

This counts parallel persistent cells, without charging the encoder,
decoder or randomness. Correlated faults, repeated reads through fresh
noise and an external history would change the model.

[Lean](NoisyDirection.lean) checks the binary channel inequality, root
bound, summed necessity and correction formula. The general channel
reduction and majority optimality are on paper. [Audit](check-noisy-direction.sh).
[Tests](test_noisy_direction.py) enumerate channel input differences
through six cells, verify exact minimum thresholds and check the corrected
five-layer direction law. [Exact calculator](noisy_direction.py).

[Shared faults](SHARED_FAULT.md) derives a worst-case correlation threshold and compares two populations with identical pair statistics.
