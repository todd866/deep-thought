# A directional clue from one fixed bit

In the [reversible transfer](ORDER_TRANSFER.md), draw n−1 independent fair
message bits. Present the 3n reply indicators starting at a uniformly random
step, in a direction chosen by an independent fair coin. Give the observer
the protocol and the presented trace. Can they guess which way it ran?

**Yes, better than chance for n ≥ 3.** For 40 blocks the best success rate
is 56.2685%. The directional clue comes from preparation. The same machine
can give exactly 50% under a different distribution with full support.

## Why there is a clue

A legal frame starts with a fixed one, followed by the message in arrival
order. Suppose a mixed frame has h ones. Every one can act as the start.
By the [rotation theorem](CIRCULAR_ORDER.md), no other offset works. An
offset fixes the marked message uniquely, even when different offsets
give the same message. Those offsets are separate outcomes in this
experiment. The reverse presentation has n−h valid starts because
[reversal complements the bits](TIME_DIRECTION.md).

Thus the probability that the presentation is forward is h/n. A frame
with 30 ones and 10 zeros gives 75%. The constant all-ones frame is
exceptional. Its equally spaced pulses look identical in either direction
up to rotation and give 50%.

## Changing the source alone

Give each individual message weight f(h), then normalise over all messages.
The two likelihoods for a mixed frame are proportional to

    h f(h)    and    (n−h) f(n−h).

Their equality is necessary and sufficient for neutrality on that pair.
Choosing f(h) = 1/h gives the same likelihood to every legal linear
presentation. Every message remains possible. This distribution can be
implemented by accepting a proposed fair message with probability 1/h.
The record alone cannot distinguish this source from its reverse.

## Average success with fair messages

Let H count ones in n independent fair bits before conditioning the first
bit to be one. Conditioning multiplies the mass at H by 2H/n. For mixed
frames choose the larger count, with a fair guess on ties. By pairing H
with n−H, success is E[max(H,n−H)]/n minus 2^(−n). The subtraction replaces
certain success on the constant frame by a fair guess.

For h > n/2, (2h−n) choose(n,h) equals
n times [choose(n−1,h−1) − choose(n−1,h)]. Summing telescopes. With
m = floor(n/2), this gives

    success = 1/2 + choose(2m,m)/2^(2m+1) − 2^(−n).

| Blocks | Best success |
|---:|---:|
| 5 | 65.625% |
| 40 | 56.269% |
| 100 | 53.979% |
| 1,000 | 51.261% |

The advantage tends to zero. This is a statistical orientation of records
with an assumed step order. It provides no measure of heat or dissipation.

[Lean](DirectionOdds.lean) proves the offset counts, uniqueness, likelihood,
mixed posterior, constant tie and reweighting result. The binomial average
is a paper derivation. Run `atlas/check-direction-odds.sh` and
`python3 -B atlas/test_direction_odds.py`. Tests enumerate messages and
offsets through n = 11 and check the binomial expression through n = 100.
