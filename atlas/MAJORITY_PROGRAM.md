# When memory selects a rule

[Nine-fourths OscillatorLogic](https://github.com/todd866/nine-fourths/blob/a82a4cff24d43e6bcace8ee79a7004e656cc71c9/lean/mathlib/Unification/OscillatorLogic.lean)
proves circuit completeness with majority, negation and constants.
[MajorityProgram](MajorityProgram.lean) copies its Boolean majority
expression so the check is standalone. It adds synchronous feedback and
separate write and read ports as assumptions.

Feed a stored bit back as the third vote. Two equal votes write their
value. Opposed votes preserve the previous value. Four such cells hold
the four entries of a two-input truth table. Three fixed selectors built
from majority, constants and negation read the entry indexed by the input.
After any number of hold steps the read function equals the last written
table, regardless of the previous contents. For example the same mixed
input gives different answers after loading AND and OR. Reads leave the
state unchanged by definition. Every exact deterministic implementation
with no external copy of the program needs at least 16 distinguishable
states since its decoder must recover all 16 functions.

The construction is a standard lookup table. Its use here is to isolate
the additional feedback assumption. A physical oscillator implementation
would still need to demonstrate writing, retention and readout with noise
and without a continuing rule-specific drive. Category theory can describe
composition by mapping sequences of controls to state transformations
with concatenation acting by composition. Memory alone guarantees neither
selectable rules nor a need for categorical language.

Run `sh atlas/check-majority-program.sh` for the five theorem checks.

## How much disturbance can a stored program withstand?

[AnalogProgram](AnalogProgram.lean) replaces the four ideal latches with
real-valued cells. This is a discrete-time model. Each cell starts in
[−3,3]. At each update add the drive and disturbance to

    f(x) = x + (3x − x³)/24

and clip the result to [−3,3]. Write once with drive ±10/3 according to
the truth table, then set the drive to zero. Decode positive values as true
and use the original Boolean selector. The restoring term is the negative
gradient of (x²−3)²/96. This dissipative update assumes a common sequence
of steps and an ideal reader.

**Lean proves an exact worst-case condition.** Allow any finite number
of hidden inputs zⱼ in [−1,1] per cell and step, with additive disturbance
Σ wⱼ zⱼ. Every program survives every allowed history from every initial
state exactly when Σ |wⱼ| ≤ 1/12. This includes noise during writing.
The theorem allows correlated, time-varying inputs. Its necessity relies on
the admissibility of sustained alignment against a stored value.

A positive write reaches [1,3] even in the worst case. On this interval
f(x) ≥ f(1) = 1 + 1/12, so subsequent errors cannot push the cell below
one. Negative values follow by symmetry. Conversely for x positive the
restoring increment never exceeds 1/12, since
2 − 3x + x³ = (x−1)²(x+2). A constant opposing magnitude r above that
limit costs at least r−1/12 per step until the bit fails.

For equal weights 1/12000 the guarantee includes 1,000 channels. With
1,001 all pushing down, a cell starting at +3 first reads false after
961 hold steps. [Integer interval arithmetic](check_analog_program.py)
checks this crossing separately. Run with `python3 -B atlas/check_analog_program.py`.
The 12 Lean results are checked with `sh atlas/check-analog-program.sh`.

The channel count depends on the chosen weights. Splitting one input
among more channels at fixed total absolute weight leaves the guarantee
unchanged. Oscillators constrained to keep changing phase may never
realise the sustained worst case. The theorem makes no stochastic lifetime
or physical oscillator claim.
