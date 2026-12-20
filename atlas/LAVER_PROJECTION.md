# Laver tables as compatible finite records

For labels modulo 2ⁿ, write zero for the final label. Left distributivity
with the successor rule gives a construction row by row from the top
label down. In particular a ⋆ (b+1) = (a ⋆ b) ⋆ (a+1), with wraparound.

The [source library](https://github.com/Rogerhu12/laver-reflection/blob/main/LT/Orbit.lean)
uses projection modulo a smaller power of two. Coarse operations agree
exactly with projecting the fine results. For example, the first row
at size eight is 2,4,6,8 repeated. Reducing modulo four gives 2,4,2,4
repeated in the ordinary labels. The coarse system loses a period doubling.

Our independent [finite checks](test_laver_projection.py) verify the
successor rule, first-row periods and adjacent projections through
size 512, and left distributivity through size 64. Run
`sh atlas/check-tests.sh -p test_laver_projection.py`.

[Hu's preprint](https://hexagonmath.org/pdf/2612.03816v1) concerns a
different quantifier. Does every period threshold eventually get
crossed? The [Lean repository](https://github.com/Rogerhu12/laver-reflection)
reports a derivation in Peano arithmetic equating that assertion with
arithmetic reflection for certain stronger set theories. It lists the
Wholeness Axiom variants separately as outside the formalisation.
The [author's verification run](https://github.com/Rogerhu12/laver-reflection/actions/runs/49555749669)
reported success. We have not rebuilt that library. Our finite tests
supply no proof of unbounded growth, independence, or a physical model.

## A categorical reformulation

[PeriodLimit.lean](PeriodLimit.lean) constructs the inverse limit of
a countable tower of sets and proves its universal property. A family
of compatible observations lifts uniquely to a single complete record.

Any shift is a period of this record exactly when it is a period at
every level. If each level has positive fundamental period pᵢ whose
multiples are precisely its periods, the full record is aperiodic iff
the pᵢ are unbounded. A finite bound B would make B! a common period.

Lean also checks a simple example. Tick t displays t modulo 2ⁱ on
level i. Every display repeats, but the complete record distinguishes
every two distinct ticks. This example uses growing resolution and
presupposes a tick variable. It establishes no physical claim about time.

The [projective system of Laver tables](https://dehornoy.lmno.cnrs.fr/Surveys/Dja.pdf#page=18)
motivates the construction. The Lean file works with sets and compatible
maps. It does not import Hu's library or decide the Laver period question.
Run `sh atlas/check-period-limit.sh` to check the six theorems.
