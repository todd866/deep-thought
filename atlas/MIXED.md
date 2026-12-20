# The internal price of a short broadcast

In the [one-shot relay](RELAY.md), n senders observe separate arbitrary
real offsets. Each reports once to a coordinator, which broadcasts one
reliable label. Reader i sees the label and its offset plus a bit with
additive error strictly below 0.1 in magnitude. Every reader must recover
its own bit for all choices. The coordinator may discard information.

| Readers | Attainable public budget | Private links needing at least three bits |
|---:|---:|---:|
| 9 | 13 bits | At least 7 |
| 1,024 | 1,366 bits | At least 979 |

These are necessary link counts for those budgets. Giving everyone five
private symbols suffices, using the [trio code](TRIO.md) or the
[population bound](RATE.md) respectively. The minimum number of wider
links that suffices remains open here.

## Exact cost of a two-bit restriction

Give k senders at most four symbols apiece and let the relay see the
remaining r = n − k offsets exactly. Write M(r) for the optimal number
of public labels on r unrestricted offsets, with M(0) = 1. The new
minimum is **exactly 3^k M(r)**.

For each restricted link, the [conflict triangle](RELAY.md) supplies
three representative offsets. Every pair of their private symbols can
lead to opposite answers at the same observation. Because inputs vary
freely, we can substitute the witnesses for one coordinate while leaving
the other symbols fixed. Thus the 3^k representative tuples require
disjoint sets of public labels. Within each tuple the other r readers
still need a complete code. Conversely, send a trit for each restricted
input and pack those trits together with the residual code.

[Mixed.lean](Mixed.lean) proves the lower transfer for any valid residual
lower bound and provides the matching construction for any residual code.
Its numerical results use the [rounded recurrence](TRIO.md), without
assuming exact residual minima. The lower bound still applies when the
r remaining links have finite capacity.

## The large-population tradeoff

With separate fixed-length binary links each sender needs at least two
bits, by freezing all other offsets. Let r links have at least three bits.
For B public bits the verified inequality in `slope` implies

    B ≥ n log₂ 3 − r log₂(6/5).

Compared with the all-trit baseline this allows at most 0.2631 bits
of broadcast saving per upgraded link, apart from whole-word rounding.
For r positive, `upper` achieves this bound within log₂(6r) + 1 bits
using five symbols on each upgraded link. Thus the slope is asymptotically
sharp. Even unbounded private precision cannot improve the leading rate.

Suppose a private bit costs p > 0 and a public bit costs q > 0, charged
once per broadcast. If r/n tends to f, the best limiting cost per reader is

    p(2 + f) + q(log₂ 3 − f log₂(6/5)).

It is linear in f. Below q/p = 1/log₂(6/5) ≈ 3.80, all trits minimise
the limiting cost. Above it, upgrading every link is optimal in the limit.
At equality all fractions tie to leading order. Finite populations can
cross over elsewhere, as the two-reader example shows.

The logarithmic and cost statements are deductions from the finite Lean
bounds. They assume no charge for the relay's computation or code storage
and make no claim about the cost of biological signals.

Run `sh atlas/check-mixed.sh`, `sh atlas/check-rate.sh` and
`sh atlas/check-tests.sh -p '*slip*.py'`.
