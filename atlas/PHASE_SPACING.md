# The spacing of reports sets the cost of local jitter

In the [shared drift model](PHASE_DRIFT.md), independent disturbances
can force one extra bit per switch in the worst case. Fix the observed
first reports and the cost can be much lower.

Take first reports y₁ ≤ … ≤ yₙ, sorted with a known tie order.
The switch at i chooses sum if yᵢ + e + tᵢ ≥ 0. All switches share e
with |e| ≤ s. Their individual disturbances satisfy |tᵢ| ≤ d.
Both reported numbers per switch have error at most r.

Assume 0 ≤ r < 1/2, d > 0, r+d ≤ s, r+s+d < 1 and |yᵢ| ≤ r.
The last condition puts every first report in the central gate region.
For each i count later reports less than 2d above yᵢ. Call that count wᵢ.

The exact number of switch patterns is

    M = 1 + Σᵢ 2^wᵢ.

The least number of additional fixed-length bits for guaranteed input
recovery is the least k with 2^k ≥ M. This conditions on the first reports
and takes the worst case over the second reports. The first reports
themselves are given to the decoder at the precision used in the model.

## Same noise, different records

For 100 switches take r = 0.2, s = 0.4 and d = 0.001. Use levels starting
at zero and separated by 0.002, with one shared offset in all three cases.

| First reports | Patterns | Extra bits |
| --- | ---: | ---: |
| 100 distinct levels | 101 | 7 |
| 10 levels with 10 reports each | 10,231 | 14 |
| All at zero | 2^100 | 100 |

## Why the strict inequality matters

There is one all-negative pattern. Otherwise let i be the first switch
to choose sum. Its decision forces e ≥ −yᵢ−d. Every later reading at
least 2d above yᵢ therefore chooses sum even at maximum negative jitter.
Equality gives zero, which the switch counts as positive.

At e = −yᵢ−d, choose positive jitter d at i and negative jitter −d
before it. Each of the wᵢ nearby later switches can now choose either
branch independently. This realises every counted pattern.

Recording the pattern suffices because the [labelled decoder](PHASE_HIDDEN.md)
then recovers each input. Conversely every pattern has a distinct bank of
middle inputs that returns the same all-zero second reports. This makes
the lower bound apply to any joint encoding of inputs and switch choices.

[Lean](PhaseSpacing.lean) proves the full equivalence in `bits`.
[Exact tests](test_phase_spacing.py) compare the formula with drift interval
intersection. Run `sh atlas/check-phase-spacing.sh` and
`python3 -B -m unittest atlas.test_phase_spacing`.
