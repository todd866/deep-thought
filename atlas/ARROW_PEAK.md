# The strongest four-bit direction signal forces a six-step clock

Take a stationary binary process. Present four consecutive bits in their original order or reversed, with equal prior probability independent of the record. The observer knows the process law. The best possible accuracy across all such processes is **5/6**.

At equality the visible record almost surely repeats 110100, up to phase and reversal. The source can have arbitrary hidden dynamics. This is a second way to force periodic behaviour alongside the [clock-start bound](CLOCK_STARTS.md). Here the optimisation concerns direction alone. No elapsed-time counter, period or initial phase is specified.

## Why six?

Write Δ = P(1101) − P(1011). The [four-bit profile](ARROW_NOISE.md) gives optimal accuracy 1/2 + 2|Δ|. Choose orientation with Δ ≥ 0. Four windows must each have probability at least Δ, namely 1101, 1010, 0100 and 0011. Stationarity also requires at least Δ flowing out of 100 and at least Δ into 011. The six disjoint contributions give 6Δ ≤ 1. More precisely, if the one-bit frequency is p, then 3|Δ| ≤ min(p,1−p). The latter bound is attainable by stationary mixtures of the cycle and a constant record.

At the ceiling every window of positive probability follows the circuit

    110 → 101 → 010 → 100 → 001 → 011 → 110.

Each three-bit state identifies the phase and determines its successor. With probability one no zero-probability window occurs anywhere, by a countable union over starting positions. Stationarity makes the six phases equiprobable. Of the six four-bit windows, four reveal direction perfectly and two are palindromes. Thus accuracy is 4/6 + (2/6)/2 = 5/6. Reversing the sign of Δ complements the bits, which gives the reversed cycle up to rotation.

## What nearly optimal records look like

Let ε be the shortfall in accuracy from 5/6. After choosing the better orientation, probability outside the six cycle windows is at most 6ε. This is a local guarantee. A single rare defect can change phase for all later observations. The constant is sharp. A cycle of k copies of 110100 followed by one extra zero has Δ = k/(6k+1) and exactly two windows outside the circuit.

Combining this result with the independent channel law, symmetric bit-flip probability e lowers the optimal accuracy to 1/2 + |1−2e|³/3. The optimisation assumes stationarity before corruption. It does not identify an entropy-production rate or require a microscopic arrow of time.

[Lean](ArrowPeak.lean) checks the bias and variation bounds, stability, the attaining law, forced phase update and the clock conclusion for paths supported on positive windows with Δ = 1/6. The almost-sure passage, classification interpretation and sharpness family are on paper. [Enumeration](test_arrow_peak.py) covers all binary cycles through length 13 and the extra-zero examples. [Audit](check-arrow-peak.sh).
