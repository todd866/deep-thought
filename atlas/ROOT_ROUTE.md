# A reversible swap changes the cost of reading a hidden sign

In the complete [phase tree](PHASE_GAIN.md) with N = 2ᴰ leaves, compare
two known configurations. All N−1 phases are +1 except the root, which
can be +1 or −1. The observer has to tell which configuration is present.

| Allowed preparation | Distance between readings | Accuracy of one sign report |
|---|---:|---:|
| Common phase rotations | 2/N | 1/2 + 1/(2N) |
| Swap the root with the deepest leftmost phase | 2(1−1/N) | 1 − 1/(2N) |

At N = 1,024 the first experiment requires at least 262,144 independent
reports for 75% accuracy with equal priors, even allowing adaptive rotations.
The second reaches 2,047/2,048 accuracy with one report. The swap is a
separate intervention. It is fixed in advance and works for either sign.

## Why location matters

Swapping coordinates preserves the input chord distance of 2 and is its
own inverse. On the leftmost path each preceding +1 phase sends a to
(1+a)/2. Starting from zero, the last phase therefore has radius 1−1/N.
Its two opposite settings give the greatest output separation possible
for **any** input pair at chord distance 2 in this encoder.

Both experiments use the [same sensor rule](ROOT_COIN.md). The sensor
knows the candidate readings and emits one of two points a unit distance
from their midpoint along their line, with probabilities chosen to give
the true mean. The line and probabilities depend on the prepared pair.
The comparison counts reports only. It gives no cost for locating an
unknown difference, implementing the swap, or recalibrating the sensor.
It makes no universal claim about physical sensors or other encodings.

[Lean proofs](RootRoute.lean) use d = D−1. Run
`sh atlas/check-root-route.sh` and
`sh atlas/check-tests.sh -p test_root_route.py` for exact checks at D = 1…10.
