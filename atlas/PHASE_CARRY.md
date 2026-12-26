# A bounded clock with an aperiodic register

Replace the [growing counters](SWEEP_CLOCK.md) with one exact phase x in [0,1). Each lap adds a fixed rate α between zero and one, wrapping at one. A wrap selects offset zero and toggles a register bit b. Otherwise offset one leaves it alone. The reversible lap map uses the same [six writer ticks](LAP_PROGRAM.md). The display advances modulo L ≥ 2.

The combined height x+b advances by α modulo two. A small change at the wrap threshold can switch the bit. This idealised sensor uses exact real arithmetic. The range is bounded and precision is unbounded. The discrete lap update is still assumed.

## How a false period survives sampling

Sample the bit every d laps. If k+1 successive samples agree, each height difference lies strictly between −1 and 1. Each difference equals dα minus an even integer, and only one such difference fits in that interval. All k increments therefore coincide. The first and last readings also differ in height by less than one, so

    k × distance(dα, 2ℤ) < 1.

For irrational α the distance is positive. No tail of the bit trace has period d. The visible clock remains periodic. The same rotation returns arbitrarily close to its initial height at multiples of L. Indeed two of many heights sampled every L laps fall in the same small interval, and subtracting their indices gives a near return from the initial height. This last recurrence argument is on paper.

At α = √2−1 and initial height zero, sample every 985 laps. Since 2 × 985² − 1393² = 1, each sample advances by 1/(985√2+1393) modulo two. The first 2,787 samples are zero including the initial sample. Sample 2,788 is one. Between samples the bit changes as early as lap three. A display with five labels also looks fixed at those sample times.

[Lean](PhaseCarry.lean) checks the permutation, display, lift, sample bound and nonperiodicity. [Tests](test_phase_carry.py) use integer square roots for the irrational example and check rational controls and inverse updates. Run [the checker](check-phase-carry.sh) and `python3 -B -m unittest atlas.test_phase_carry`.
