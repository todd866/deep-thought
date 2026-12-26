# The exact cost of remembering a shared clock phase

Suppose the past and future each decode the same uniform phase in a clock
with M positions, correcting for the known time shift. The target joint
law of the two labels puts 1/M on each diagonal entry. A model has r
hidden states at the cut, with the two sides independent given the state.

The [general cubic bound](TOWER_TOLERANCE.md) improves here to

    r ≥ M (1−ε)²

for joint total variation error ε. We can also compute the **exact** minimum.

| Phases | Exact | 1% error | 10% error | 25% error | 50% error |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 5 | 5 | 5 | 5 | 4 | 2 |
| 24 | 24 | 24 | 21 | 15 | 6 |
| 1,024 | 1,024 | 1,009 | 871 | 640 | 256 |

The table is attainable for the pair of labels. For richer past and future
records it is a necessary bound by applying both decoders to the model.
This concerns one cut. Requiring an autonomous generator that works at
all times may cost more. For instance the [phase tower](TOWER_MEMORY.md)
reveals 1,024 shared counter residues at 2,048 frames per side. Its angle
information imposes much stronger constraints beyond this counter.

## Compute the minimum with rational arithmetic

Scale probabilities by M so each diagonal target has mass one. Write
A = M(1−ε) = N+f with N integral and 0 ≤ f < 1. Divide N by r to obtain
N = rk+b with 0 ≤ b < r. Then the model exists exactly when

    rk² + b(2k+1) + 2k√f + f ≤ M.

[Calculator](phase_cost.py) checks the sign of the remaining budget before
squaring, so rational tolerances require no floating-point decisions.

## Derivation

Overlap with the target is the sum of the diagonal entries capped at one
in scaled units, divided by M. In a mixture of product laws, capping after
addition never gives more overlap than adding the separately capped
entries. For a component of scaled mass s and normalised factors p,q,
the sum of square roots of its diagonal entries is at most √s by
Cauchy–Schwarz. Each capped entry is at most its uncapped square root.
Summing and using Cauchy–Schwarz again gives the square bound.

For the exact answer assign each component a share x of the required
scaled overlap. Shares can be reduced to total A if the separately
capped masses exceed it. Among entries between zero and one totalling
x, the minimum sum of square roots fills floor(x) ones and one fractional
entry. This follows by moving mass between two fractional entries until
one hits an endpoint, using concavity. A component therefore costs at least

    C(j+u) = (j+√u)²,   j integral, 0 ≤ u ≤ 1.

This function is concave on each unit interval. Applying the same endpoint
argument across components leaves at most one fractional share. Move the
fraction to a smallest integer base since its surcharge grows with that
base. If the largest and smallest bases differ by at least two, transfer
one full unit from the largest to the smallest. The cost cannot increase,
even when the smaller carries the fraction. Repeat until the bases are
balanced and put the fraction on a smallest one. Summation gives the
criterion above.

For sufficiency assign disjoint labels to all full and fractional entries.
This uses at most ceil(A) ≤ M labels. Within each component take the outer
product of a vector with itself, with entries one for full labels and √f
for a fractional label. Its total mass is exactly the stated cost and its
diagonal gives the assigned overlap. Scale up to use any remaining mass,
which cannot reduce overlap, then divide by M. For A = 0 any model works.

## Verification

[Lean](PhaseCost.lean) proves the square bound for finite mixtures on the
diagonal, the cell and cap inequalities and the balancing step.
[Audit](check-phase-cost.sh). The full exact optimisation proof above is on
paper. [Tests](test_phase_cost.py) compare all integer weight allocations
by dynamic programming through 80 phases, construct the full candidate
matrices through 32 phases and check threshold decisions up to 2¹⁰⁰ phases.
The weight search suffices as an independent numerical comparison because
for integer M the optimal cost allocation can fill all but one component
with integer squares and put the remaining integer weight on the last.

[Running a phase clock](PHASE_RUN.md) studies the cost of maintaining every increment over many turns.
