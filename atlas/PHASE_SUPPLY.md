# When every finite pattern still gives no clock advantage

Suppose every finite word over the input alphabet occurs arbitrarily
late. For any positive m, recovering the current step modulo m with
guaranteed zero error costs exactly m internal states. A constant input
costs the same. An ordinary counter attains this bound, even with
reversible updates.

The reader observes from an unknown start after any fixed warm-up. At
each start some finite output prefix must identify its phase among all
eligible starts. There is no common deadline. A deterministic finite-state
machine produces each output and next state from the current input and
state. Only its internal states count. The decoder sees no external
timestamp. The statement concerns worst-case exact recovery. It gives
no bound on typical error, predictive value for other tasks or energy.

## The obstruction

Every word occurs at every phase. Repeat that word m times with padding
so successive starts are one modulo m apart. The resulting finite word
must itself occur arbitrarily late.

Now consider only occurrences starting after warm-up. Suppose each
finite word we see occurs at r or more distinct phases. Take a word
minimising the number of pairs (machine state, phase) seen at its
occurrences. Every extension to the right that occurs retains all
those pairs. If two phases share a state, extend at one occurrence until its
decoder can finish. The other pair still occurs with the same extension.
Determinism makes the outputs identical, contradicting exact recovery.
So at least r states are necessary. This handles adaptive waiting even
when no input period exists.

## How much can a repeating input save?

Allow a family S of positive repeat intervals. Every input prefix must
reappear at every multiple of some D in S, which may depend on the
prefix. Among all such inputs and machines, the exact minimum is

    min over D in S of m / gcd(m,D).

The construction allows natural-number input symbols, so all D phases
can be labelled separately. The [pulse construction](PULSE_READ.md) attains the same minimum
with a binary sensor and a binary display if waiting is allowed.

For the lower bound, repeat a prefix long enough to include the chosen
word and its starting offset. Its copies realise m / gcd(m,D) phases.
For equality, choose a minimising D and expose the step modulo D. The
[block construction](BLOCK_MEMORY.md) produces the target phase
immediately. An empty family admits no input.

This optimises over allowed signals. A fixed signal may cost more.
For a 12-step target, allowing either a 4- or 6-step grid costs two
states at best. Joint access adds the 12-step grid and costs one.
For a sensor inspecting arbitrary finite subsets of a bank, include
the joint least common multiples. The [odd wave](ODD_MEMORY.md)
specialises the general obstruction to the missing power of two.

[Lean](PhaseSupply.lean) · [Axiom check](check-phase-supply.sh) · [Finite checks](test_phase_supply.py)
