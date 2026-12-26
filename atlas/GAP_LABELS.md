# The cost of a visible clock and the cost of its hidden motion

The [gap bank](GAP_BANK.md) minimises the sum of local state counts. The [pulse model](PULSE_GAPS.md) allows any completed interval of 2d+1 moves with 0 ≤ d ≤ B. The launch state is known. Each component runs its own fixed deterministic update on every move, including silent moves. Read the joint display only at registrations. Require exact decoding for all finite sequences. Hidden states do not pass between components.

## A comparison at 243 possible intervals

| Design | Sum of local label counts | Sum of local state counts |
|---|---:|---:|
| Full displays on 5, 7 and 9 cycles | 21 | 21 |
| Five ternary displays on 3, 9, 27, 81 and 243 cycles | 15 | 363 |

Both entries are attainable. The first minimises hidden state cost, even allowing partial readout, because full access could only help. The second minimises display cost, then hidden cost subject to that display budget. At 210 intervals, the previous full-display optimum costs 19 and the minimum display budget is also 15. The 363 lower bound uses saturation at 243.

## What a spatial resolution constraint buys

Suppose labels on separate circular tracks must each be locally readable against any arc error strictly below ε. For two or more distinct labels, adjacent gaps including the wrap must be at least 2ε, or their midpoint is ambiguous. Thus r labels require perimeter at least 2εr, attained by equal spacing. A constant display can be omitted. If errors can equal ε, the threshold is strict. We charge total length across tracks. We assume a readout can map a hidden state to any label. This is a model for readout marks, with no price assigned to the mechanism that moves between them.

This derives a linear cost per **visible label**. Charging the same amount for every internal phase additionally requires local resolution of every phase. A joint observer can do better on readout length when hidden phases share a label.

## Exact label capacity

For local alphabet sizes rᵢ put M = ∏ rᵢ. Necessarily M ≥ B+1 by considering a single pulse. Conversely use a common phase schedule of period 2M. At move t show the mixed-radix digits of floor(t/2) modulo M. Each component can run a local copy from the same known start. From any known t the next pulse advances this quotient by d plus a known parity correction. The observer recovers d, hence the next t, recursively. No external stopwatch is used by the decoder. A shared initial phase and a common move count are assumptions.

The inequality r³ ≤ 3ʳ for positive integers gives a minimum total label count of 3k when B+1 = 3ᵏ. The ternary construction attains it. Exhaustive partition enumeration confirms that five ternary displays are the only minimum label sizes for 243 intervals.

## Why small readouts force long internal cycles at saturation

Consider k ternary displays, M = 3ᵏ intervals, and the sequence g(t) of joint labels at moves 2t+1. Every window of M consecutive entries must be distinct. A prefix of 2t immediate pulses reaches move 2t, and the next gap can select any of the M entries. Since exactly M labels exist, sliding the window one place forces g(t+M)=g(t).

Each individual displayed sequence therefore has least period dividing 3ᵏ, hence a power of three. Any j of the displays jointly realise all 3ʲ tuples. If all j periods were less than 3ʲ, each would divide 3^(j−1), too short for that many tuples. Sort the displays by their periods and apply this argument to each initial block. The j-th period is at least 3ʲ. A finite local process needs at least as many internal states as the least period of its output, even when transient states are allowed. Here one sampled step comprises two moves. Thus the total internal count is at least 3 + 9 + … + 3ᵏ.

For equality, component j advances one position around a 3ʲ-cycle each move and shows only its highest ternary digit. Together the digits reveal the move number modulo 3ᵏ. Doubling is invertible modulo that odd period, so consecutive readings determine d.

## Checks and limits

[GapLabels.lean](GapLabels.lean) verifies the pitch and perimeter inequalities, schedule, alphabet criterion and ternary budget. [TernaryDepth.lean](TernaryDepth.lean) verifies the sliding-window identity, period divisibility, block bound and local hidden-size lemma. The sorted sum and digit implementation above combine those lemmas on paper. [Tests](test_gap_labels.py) check the budgets, all 9! joint encodings with two ternary labels, local digit cycles and the mixed-radix scheme. Run `atlas/check-gap-labels.sh`, `atlas/check-ternary-depth.sh` and `python3 -B atlas/test_gap_labels.py`.

The sums here count distinct local states or marks. Neither is a count of bits, energy expenditure or spatial dimensions. Shared internal hardware, probabilistic errors, or joint sensing of ambiguous marks would change the optimisation problem.
