# A clock gains a writable channel while its three-bit counts stay fixed

In the [five-phase example](LOCK_MIX.md), require frequencies 2/5 for 111
and 1/5 each for 011, 110 and 101, with every other triple forbidden.

* A four-tick limit on consecutive ones forces the cycle 01111. Rate zero.
* A five-tick limit permits **0.3704571988… bits per tick** in the limit.
  A concrete 50-tick code has **44,803 messages** or 15 whole payload bits.

The distinction survives exact empirical counts. The sender can choose
messages deliberately. They need not rely on a random source to produce
the prescribed counts.

## An encoder with a known block boundary

Write each symbol as 0 followed by 2+d ones, with d in {0,1,2,3}.
For n symbols require Σd = 2n. The resulting block has 5n bits.
Each symbol contributes one each of 011, 110, 101 and d copies of 111,
counting triples by their starting position. Every next block begins 01,
so this includes the final two triples across an arbitrary join.
A reader recovers the digits by counting ones between zeros. The final
run ends at the known boundary.

Conversely the forbidden triples force at least two ones after each zero,
and the cap allows at most five. The counts force n zeros in a block
of length 5n with these aligned boundaries. Thus the exact code size is

    Cₙ = [x^(2n)] (1+x+x²+x³)^n.

[Encoder and decoder](lock_capacity.py) rank the allowable digit strings
using counts of completions. At each position the four possible next
digits partition the remaining rank interval. For fixed binary payloads,
use ranks below the largest power of two no greater than Cₙ.

| Ticks | Whole payload bits |
| ---: | ---: |
| 25 | 6 |
| 50 | 15 |
| 100 | 33 |
| 500 | 180 |
| 5,000 | 1,845 |

The frequency guarantee concerns complete aligned blocks, counting triples
that start inside them. It does not conceal the message from an observer
who sees the order of triples or arbitrary shorter windows.

## Limiting rate

Let r be the positive root of r³−r−2 = 0 and Z = 1+r+r²+r³.
The weights pᵢ = rⁱ/Z have mean digit two. This follows by clearing the
denominator. The mean increases strictly with log r since its derivative
is the variance. Every valid n-digit string therefore has the same
probability r^(2n)/Zⁿ under independent draws. Hence Cₙ ≤ (Z/r²)ⁿ.

For a matching lower rate choose counts c₂ and c₃ by rounding np₂ and
np₃ down, then c₁ = 2n−2c₂−3c₃ and c₀ = n−c₁−c₂−c₃. Each differs from
npᵢ by a bounded amount, hence all are nonnegative for sufficiently large
n. The multinomial count of this one type is a lower bound. Stirling's
formula gives log₂ Cₙ / (5n) → H₂(p)/5 = log₂(Z/r²)/5.

## Stationary sources with arbitrary hidden memory

The same rate is optimal even when only the stationary triple probabilities
are prescribed, under the same cap. More generally take the connected
context graph of [Lock Mix](LOCK_MIX.md), with a,b positive as there.
Write D for extra ones at each visit to the all-ones vertex v. A run cap
N−1+K restricts D to 0 through K with mean a/b. Let h_other be the sum
over contexts other than v of their stationary mass times the entropy of
the observed next-bit distribution there. Then the largest entropy rate is

    h_other + b max H₂(D).

Indeed the current context and the stage within a visit are known from
the past. Conditioning on only these gives an upper bound on next-bit
entropy given the whole past. At v the stages ask successively whether D
continues. Their weighted entropies sum to b H₂(D) by the chain rule.
The expanded Markov chain attains equality since its stage determines
the next-bit law. In the example h_other = 0 and b = 1/5.

For 0 < a/b < K the maximiser is proportional to rⁱ on 0 through K,
with r chosen for the mean. Its log probability is affine in i, so
the entropy inequality gives the same upper bound for every feasible
distribution. The endpoint a/b = K forces D = K. This is a constrained
coding result, not a claim that physical oscillators implement the encoder.

[Lean](LockCapacity.lean) verifies the finite entropy inequality in natural
log units, the cubic root bracket, mean identity and affine log form.
[Audit](check-lock-capacity.sh). [Tests](test_lock_capacity.py) round-trip
all 44,803 messages with exact cross-boundary counts and check rates and
invalid inputs. The asymptotic and stationary entropy arguments are on paper.

[Self-framing version](LOCK_FRAME.md) recovers boundaries and playback direction from unaligned clips at the same limiting rate.
