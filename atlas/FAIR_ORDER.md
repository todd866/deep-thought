# Every site moves and a signal still never arrives

Give every site of a 4 × 4 × 4 periodic cubic lattice six turns in
each block of 384 updates. No site goes twice in a row. The gap between
turns is at most 224 updates. Yet there is a fixed order, independent
of the gates, under which no white site's full history reveals anything
about the initial black inputs beyond its six neighbours, given those
six values and its own initial state.

## What fails under fair activation

Colour the sites as on a checkerboard. Each has q possible symbols.
An activation permutes just that site's symbol conditional on its
neighbours. Each gate is fixed and can vary between sites. Include
any local memory in the q symbols. Inputs are initially at black
sites, and white sites have a fixed preparation. A schedule is fair
when every site gets infinitely many turns.

Pass through the black sites in a fixed order q! times. Each site
keeps seeing the same neighbours, so its permutation returns to the
identity. Repeat on white. Repeat the whole block forever. Here q = 3,
and consecutive visits to one site are separated by 32 or 224 places.
Each colour class can be swept in any order because its gates do not
read one another. Parallel sweeps in the proof therefore describe
the serial order too. Within a sweep a particular site's value changes
only at its own turn. No broadcast signal is assumed.

At the kth white sweep of any block the white symbol is exactly the
kth power of the gate selected by the initial black neighbourhood,
applied to the initial white symbol. Black sweeps leave it untouched.
This argument works on any finite bipartite network of this form.

If a white register must eventually display the correct answer on
every fair run and may never display an incorrect one, its task must
therefore depend only on its initial neighbourhood. Conversely, freeze
black sites and exchange blank with the local Boolean answer on every
white activation. The answer appears on the first turn and every other
turn thereafter. This is a sharp criterion for a **transient** answer
with a ternary register. An initially blank answer cannot be permanently
latched on all fair runs, since every block restores the initial state.

For one independent Boolean rule at each of the 32 white sites that
leaves 32 × 64 = 2,048 bits of possible local truth tables. This is the
six-neighbour case of paper 151. Here it follows from a requirement on
event order. A passive observer can retain the whole history of a site
and still cannot distinguish two settings that differ only farther away.
Correlated inputs can support predictions about distant sites. The result
compares interventions holding the neighbourhood fixed.

## What a stronger requirement on order buys

In any finite state machine with reversible actions, suppose each of
finitely many initial states can reach its own target under some finite
word. **There is one finite word that visits each target from its
corresponding input, even after any preceding actions.** The successful
prefix can depend on both input and past. This does not synchronise
the answers or protect against an earlier wrong answer.

Any past induces a permutation, so repeating it sufficiently many times
undoes it. List the finitely many pairs of target label and current state
from which success is reachable. Given a word serving some of the pairs,
append its undoing, then a path serving the next pair. The previous hits
still occurred. Induction finishes the list. Conversely an empty past
already gives individual reachability.

A schedule containing every finite word arbitrarily late therefore
visits each reachable answer repeatedly. For independent identically
distributed activations on a finite alphabet with positive probabilities,
a particular nonempty forcing word has probability p > 0 in each disjoint
block of its length. The miss probability after k blocks is at most
(1 − p)^k. There is no efficiency guarantee. A schedule in which every
site gets its share need never contain the relevant ordering.

## Three sites

Let a relay copy a fixed source and an output copy the relay. Each
exchanges blank and the parent bit if the parent is present, otherwise
it waits. From blank, neither ever displays the wrong bit. Repeating
relay, relay, output, output erases the relay's display before the output
can see it. In contrast output, relay, output visits the answer from
every reachable preparation. If the relay is already occupied the first
output turn suffices when the output starts blank. Otherwise the last
one does. Exhaustion gives no shorter universal word for this example.

The [tree clock](BRANCH_TIME.md) assumes synchrony. The [asynchronous
meter](RING_ASYNC.md) allows unbounded memory and a different update
law. Here the supplied resource is a constraint on order. The model
does not explain where that constraint comes from or assign durations.

## Checks

[Lean](FairOrder.lean) verifies the sweep formula, return, local trace,
necessity, alternating local answer and general forcing word theorem.
Serialisation, the cubic counts and random scheduling argument are on
paper. [Tests](test_fair_order.py) check serial traces for selected
gates and the entire three-site relay graph with a fixed source.

```sh
sh atlas/check-fair-order.sh
sh atlas/check-tests.sh -p 'test_fair_order.py'
```
