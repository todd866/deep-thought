# How noise weakens the shortest binary evidence of direction

In a stationary binary record, three consecutive outputs always have the same distribution in either direction. At four outputs there is exactly one possible independent difference. Write

    Δ = P(1101) − P(1011).

The total variation distance between four-bit clips and their reversals is 4|Δ|. With equal prior odds the best playback classifier succeeds with probability 1/2 + 2|Δ|. The length is fixed independently of the data.

## A cubic law for any stationary binary record

Suppose each recorded bit is independently passed through the same channel. Let l and h be the chances of reporting one given a zero and a one respectively. Then

    Δ after noise = (h − l)³ Δ before noise.

The advantage above chance is multiplied by |h−l|³. Independent 10% flips preserve 51.2% of that advantage. Inverting every bit preserves it all. The statement allows asymmetric errors. It assumes no correlated errors and concerns noise applied after recording.

Why a cube? For a word abcd write σ(1)=1 and σ(0)=−1. Stationarity balances the incoming and outgoing probability at every three-bit word. Solving these equations gives

    P(abcd) − P(dcba) = σ(a) [σ(b) − σ(c)] σ(d) Δ / 2.

Only eight words contribute. The expression has three factors sensitive to contrast. Summing the channel probabilities gives the cubic rule. No Markov or independent-input assumption enters this part.

## The best three-input rule changes with bias

Now restrict to the [sliding binary rules](GAP_ALPHABET.md) on three independent flags at a time. Label the rarer flag 1 with probability p ≤ 1/2, put q = 1−p and t = p/q. Over all 256 fixed truth tables,

    max |Δ| = p² q⁴ max(1+t−t², 2t).

Two representative rules achieve the envelope. Output one on the listed triples and zero elsewhere.

| Regime | Triples | Truth table mask |
| --- | --- | ---: |
| p below (3−√5)/2 ≈ 0.382 | 001, 010, 011, 110 | 78 |
| p above this value | 000, 010, 011, 100 | 29 |

At the crossover both work. Noise with nonzero channel contrast preserves this ranking. At the register's p = 1/4 the optimal four-output accuracy is 1/2 + 198/4096 ≈ 54.83%, dropping to 52.475% at 10% independent flips. The earlier forbidden-word rule gives 1/2 + 162/4096 ≈ 53.96% without noise. Optimising the chance of a correct answer differs from finding a word that certifies direction without error.

## Verification

[Lean](ArrowNoise.lean) verifies the probability profile, channel stationarity, total variation and cubic attenuation. [Axiom audit](check-arrow-noise.sh).

The [exact enumeration](test_arrow_noise.py) certifies the optimisation for the whole interval of biases. Bit j of the mask is the output on the binary representation of j. For each rule enumerate all 64 six-input words. Group their signed contributions to Δ by number of ones. After cancelling and factoring p²q⁴, only a quadratic remains. For each sign, one of the two proposed envelopes exceeds or equals it throughout [0,1]. The test checks this by expressing the difference in the nonnegative basis (1−t)², t(1−t), t² and verifying all three coefficients. It also checks four channels against every rule at p = 1/4. The finite search is separate from Lean. No priority claim is made.
