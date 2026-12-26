# What a reversible reader loses when it starts blank

The [three-state reader](DIAL_EVENT.md) overwrites its memory. Could a larger reversible machine do the same job forever?

**For a finite reversible source, a finite reversible reader that can start blank at every phase and must eventually be right at every step can compute exactly the current-state functions already determined by the current observation.** The settling time may depend on the starting state.

## The return argument

Write s for the source, a(s) for its observed symbol, and b for the reader's blank state. Advance the source by a permutation and update memory by a permutation selected by the symbol. Report using the current symbol and memory before the update. Reporting after the update fits too, by composing the report with that symbol's update.

The joint update is a permutation. From (s,b) it returns exactly to (s,b) arbitrarily late. If all sufficiently late reports are right, the blank report must already give the required answer for s. This holds for every s. Conversely, if the answer is determined by a(s), a one-state reader suffices.

This is a constraint on continuous reporting. A reader allowed to issue a single answer and stop need never face its return. A source-dependent initial memory can also evade the argument. For instance, preload the actual phase and direction, then advance that private dial by a permutation in step with the source.

## Applying it to an internal event

On the dial, a source state includes phase and sign of motion. The required answer is the event on the incoming edge, so it is a function of that state. The same reading 11 requires forward, backward or silence depending on the previous reading. Start blank at the endpoint of each candidate edge. There is no demand at initialisation.

Take P = 2n/gcd(2n,d) updates per tour. Each tour acts by a permutation of the K memory states. Within K tours the blank recurs, at which point that incoming edge must be reported. The three answers cannot all be correct. In at least one run, the error recurs every kP updates for some k ≤ K, giving a lower error frequency of at least 1/(KP) on that run. This holds even if the three tours induce different permutations.

## How much memory buys a finite lifetime?

For correct reports on steps 1 through H, the return argument requires K > H/P. A construction uses at most 1 + 4nH states. List the possible sensor words from all 2n phases in both directions. Use one state per distinct prefix through length H, including the blank empty word. For each incoming symbol, appending it wherever legal is injective. Pair unused domain states with unused images to complete a permutation. Report from the last symbol of the stored prefix and the incoming symbol. No external counter drives this machine. The prefix length is already inside it.

Thus for a fixed dial, the reversible state count grows linearly in the guaranteed lifetime, or logarithmically in bits. These are memory bounds, with no heat estimate. A physical implementation could exchange information with an environment. Neither the source's reversibility nor the theorem requires the reader alone to be closed.

[Lean](DialReturn.lean) checks bounded return, the general necessity theorem and the dial contradiction in units of tours. The prefix upper bound and error frequency derivation are on paper. [Tests](test_dial_return.py) construct the actual permutations through 16 ticks and exhaust all reader updates with up to three states on a six-tick dial. [Axiom audit](check-dial-return.sh).
