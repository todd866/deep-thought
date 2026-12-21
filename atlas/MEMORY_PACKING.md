# Hidden memory has a multiplicative state cost

Let a controller apply two involutions K and J per command, in that order,
with K preserving the command. Fix a nonempty word w of length m. Let D
count distinct rotations of w and its reversal together. The controller
has S possible states. Only commands are observed.

## Exact capacity

If k different starting states all emit ww, then **S ≥ kD**. For each
distinct length-m window u in the rotation and reversal list, choose
one way of reaching it. A forward window uses an iterate of the update.
A reversed window uses K at the final position of the corresponding
forward window. The same operation works from every start. Reversibility
keeps the k images distinct, and different windows cannot share a state.

The bound is attained for every w and k by carrying an unchanged memory
value alongside the [minimal controller](FINITE_RIGIDITY.md). This
construction retains the value indefinitely. The count concerns internal
states, with no assertion that a command observer can retrieve the value.
In particular, retaining b arbitrary binary digits alongside this output
requires at least 2^b D states under the common-output assumption.

## A clock hidden behind a clock

Suppose the record contains k+1 consecutive copies of w. Each of the
first k word boundaries starts two copies. If S < kD, two of these
boundaries must have the same state. Cancelling their common prefix
by injectivity proves return to the initial state after q words for
some 1 ≤ q < k. The command sequence then repeats indefinitely.
No controller reset or prior internal period is assumed.

For k = 2, three copies force a one-word return below 2D states.
Two copies can fail. On residues modulo five take K(i) = −i and
J(i) = 1−i with labels ABAAB. Starting at zero produces ABAABA,
then B where the apparent repetition predicts A. Here D = 3 for ABA
and S = 5. This finite counterexample is checked in Python.

The strict capacity inequality is necessary in general. An alternating
output AB has D = 2. With 2k states one can run a counter modulo k,
incrementing on A and holding on B. K reflects the counter about
−1/2 on A and zero on B. J negates it and flips the visible symbol.
The first full return is after k pairs, however long the output is
observed. This example uses all states along one trajectory.

[Lean](MemoryPacking.lean) uses n = m−1 and a counter modulus of k+1
to guarantee positivity. The [transport lemma](FiniteRigidity.lean)
supplies a common injection for each window. Run
`atlas/check-memory-packing.sh`, `atlas/check-finite-rigidity.sh`
and `python3 -B -m unittest atlas.test_memory_packing`.
[Tests](test_memory_packing.py) enumerate compatible binary controllers
through five states and check the active counter through modulus 49.
