# Every fixed group size eventually pays a communication penalty

[Trios](TRIO.md) achieve the optimum for nine readers. At 66 readers,
22 independent trios require 96 bits even with joint packing. A shared
encoder needs **at most 95**. This is a sufficient population for a gap.
The first crossover and the exact optimum at 66 remain open here.

Keep the same model. A coordinator knows arbitrary real offsets and
broadcasts one reliable label. Each reader knows its index and observes
its own offset plus a bit with additive error strictly below 0.1 in
magnitude. Every reader must recover its own bit in every case.

## The rate

For n positive let M(n) be the minimum number of labels. The finite
bounds proved in [Rate.lean](Rate.lean) are

    (5/2)^n ≤ M(n) ≤ 3n ceil((5/2)^n).

The converse iterates the earlier row-counting bound. For the upper bound,
divide each offset modulo two into five bins. Each candidate label specifies
a pair of adjacent bins for each reader. The existing local decoder works
when every offset lies in its assigned pair.

There are 5^n possible bin patterns. Each pattern is covered by at least
2^n of the 5^n candidate labels. For d = ceil((5/2)^n), at most half of
all ordered lists of d labels miss a specified pattern. Lean proves this
by integer arithmetic. After 3n such blocks, the fraction missing any
pattern is at most 5^n / 8^n < 1. Hence a fixed list covering everything
exists. The coordinator sends just an index into that list.

## Consequences of the finite bounds

Taking base-two logs and rounding up costs less than one extra bit.
Since ceil(x) ≤ 2x for x ≥ 1, the excess above n log₂(5/2) is at most
log₂(6n) + 1 bits. The optimal rate therefore tends to **1.321928 bits
per reader**. A reader recovers one bit, but the message must work for
all possible continuous offsets.

For any fixed cap K on independent group size, every permitted group
of size k needs strictly more than (5/2)^k labels because that number is
never integral. The smallest per-reader excess in log₂ labels among
k = 1,…,K is strictly positive. Independent groups with arbitrary offsets
realise the full product of their used alphabets. Their excess thus grows
at least linearly, eventually exceeding the logarithmic overhead above.
This allows mixed group sizes and optimal packing.

The rate limit is a paper deduction. [Independent groups](PARTITION.md)
now gives a Lean proof of the fixed-cap penalty. Lean checks the finite
bounds and the 66-reader comparison with 20^22. Run
`sh atlas/check-rate.sh` to audit the proofs.

The construction gives no efficient search or storage guarantee for the
shared list. A biological network could favour smaller groups if collecting
offsets or maintaining a large decoder costs more than sending extra bits.
The result alone establishes no biological mechanism.
