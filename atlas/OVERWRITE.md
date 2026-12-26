# A reusable display can hide a growing history

A one-bit display accepts either command, 0 or 1. After each command it
shows the latest bit. What does it cost to run this familiar operation
with reversible internal updates?

[Overwrite.lean](Overwrite.lean) gives an exact answer for any finite
alphabet. With P commands, H possible starting states and n ≥ 1 writes,
the minimum number of internal states is

    H × Pⁿ.

Each command acts injectively on the whole state. The controller uses
the same action for a given command regardless of history. Every command
sequence must work, including every prefix. The display is a fixed
function of state. No outside clock, feedback or discarded register is
available to the controller.

## Why the past survives

From the final state, read the last command. Invert that command on its
image and repeat. This recovers the entire word and the starting state
when the length is known. The proof counts the disjoint images at each
step. For a binary display after ten writes from one start, 512 internal
states show zero and another 512 show one in a minimal realisation.

A matching construction uses n blank slots and retains the starting
label. Rotate the oldest slot to the front and swap the blank symbol
with the requested symbol there. Each step is a permutation. On write
n+1 a used slot returns, so correct overwrite is no longer guaranteed.
The lower bound rules out a cleverer permutation that would always
succeed for another step at that capacity.

## The limit of finite descriptions

On a two-sided tape indexed by integers, each command shifts the tape
and swaps a single symbol at the origin. Lean checks both inverse laws.
From a prepared blank negative half, a single fixed machine works for
every finite prefix. The supply of blanks is a substantive assumption.

Suppose a projection π to a finite set preserves the display and obeys
π(Tₚ x) = Uₚ(π x) for every command p and tape x. The theorem
`noFiniteFactor` rules out all Uₚ being injective for P ≥ 2. Otherwise
the finite model would work for every horizon, violating the count.
This is the categorical constraint. The projection must respect the
action of composed commands. Even demanding this only on the reachable
prepared states would suffice for the counting argument.

A display alone can always be simulated by overwriting a single symbol.
The obstruction concerns retaining reversibility as well. The bound
counts states, not geometric dimensions, and gives no heat estimate.
No claim about physical oscillators follows without a control model.

See [single writes and periodic inputs](REVERSIBLE_BLOCK.md).
Run `sh atlas/check-overwrite.sh` for the six theorems.
Run `sh atlas/check-tests.sh -p test_overwrite.py` for finite register checks.

[Imperfect tracking](FEEDBACK_CREDIT.md) gives the sharp cumulative
advantage of a single-state readout on independent fair inputs.
