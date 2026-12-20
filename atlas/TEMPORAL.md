# A public history can hide whether a system is reversible

Take n copies of the [selector](SELECTOR.md). At each step the hidden
state s contains n trits. Fresh input x contains n bin pairs. Each trit
chooses a permutation of its local input cell. Let u be the resulting
vector of transformed cells and y the vector of public labels read from
u. An arbitrary deterministic function F updates the state to F(s,y).
It can couple every coordinate to every other coordinate.

## Passive observation

For any initial state and any update law, every finite public word has
the same probability as under the memoryless base table, **provided
the input cells are independent and uniform across sites and steps,
and the observer sees only the public labels**. This covers the joint
history, including temporal correlations. Individual labels need not
be equiprobable.

The map from an entire input tape to its transformed tape is a bijection
for a fixed starting state and law. To invert it, use the starting state
to undo the first permutation. The transformed cell gives the public
label and hence the next state. Repeat. This argument works even when
the update law forgets everything. Lean proves the equality by finite
sums, without probability axioms.

## The hidden distinction

Define the full step as (s,x) ↦ (F(s,y),u), keeping the transformed cell.
Lean proves it is bijective exactly when each fixed-label state update
is injective. Keeping s gives a bijection. Resetting s to zero gives
exactly 3^n preimages per reachable full output. This counts logical
preimages. No thermodynamic cost follows without a physical model.

The tape bijection fixes the initial state. The full step allows it to
vary. That distinction explains how both results can hold simultaneously.

## A controlled intervention

For a prepared starting state s and desired first label y, choose an
input that produces y. Then supply the diagnostic cell (4,2) at each
site. The second response identifies F(s,y). One response alone cannot
distinguish update laws from the same start. Any two distinct laws can
therefore be separated in two steps with an appropriate preparation.
Learning an arbitrary law can require many preparations.

For one site starting at trit 1, the same diagnostic cell twice gives
the following [exhaustively tested example](test_slip_temporal.py).

| Update rule | Public sequence |
|---|---|
| Keep the trit | 7, 7 |
| Reset to zero | 7, 4 |
| Add the public label modulo three | 7, 6 |

This construction assumes a step order. It does not derive time or
identify a physical substrate. It isolates what can be inferred about
reversibility when an observer has limited access to inputs.

[Lean](Temporal.lean) checks the general results. Run
`sh atlas/check-temporal.sh` and `sh atlas/check-tests.sh -p '*slip*.py'`.
