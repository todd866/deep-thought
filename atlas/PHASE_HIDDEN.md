# When the choice of measurement needs its own record

Use the [three-channel experiment](PHASE_ORDER.md). The two reported
numbers each have absolute error at most r. The switch sees the first
report with an additional unknown error of at most s. All errors can vary
independently. The decoder must recover the three input signs for every
allowed error.

| Information retained | Exact condition for guaranteed recovery |
| --- | --- |
| Both reports alone | r + s < 1/2 |
| Both reports and which second channel ran | r < 1/2 and r + s < 1 |

These thresholds optimise over all deterministic switches from a real
comparator input to a binary choice. The first channel stays fixed.
With reports alone, switch to sum at 1/2. With the branch recorded,
switch to sum at zero. Both rules use difference below their threshold.

## The cost of leaving the branch unrecorded

For r = 0.2 and s = 0.4, 100 independent copies require exactly 100
additional bits for guaranteed recovery. Recording the choices suffices.
Even an encoder with access to all the true signs, hidden comparator inputs
and reports cannot guarantee recovery with a shorter fixed-length record.

Why? Every switch admits a pair of distinct inputs with identical reports
in this regime. Choosing a member of the pair independently in each copy
gives 2^100 possible inputs producing the same observed data. More generally
this needs n extra bits for n copies. The proof uses the same switch across
copies. This is a worst-case storage result, with no probability model or
thermodynamic assumptions.

## Why an arbitrary switch cannot improve the first threshold

At gate level zero, two different inputs can both return zero on the
second channel if different branches are possible at the same first
report. To avoid ambiguity, the switch must therefore be constant on every
comparator interval of radius s around each first report in [−r,r].
For positive s, overlapping intervals propagate that choice across the
entire middle region. When r+s reaches 1/2 this conflicts with the opposite
choices required at the outer levels. For zero s the two-reading
[packing bound](PHASE_ORDER.md) already forces r < 1/2.

[Lean](PhaseHidden.lean) proves both optima and the exact bit count
in `optimal`, `labelledOptimal` and `exactPrice`. Run
`sh atlas/check-phase-hidden.sh` and `python3 -B -m unittest atlas.test_phase_hidden`.
