# A permanent switch carries a clock

Consider a reversible system whose display changes once and then keeps
its new value forever. The display can be a single bit. The full state
must distinguish **every elapsed age** since the switch, even if we do
not know which of many possible starting states was used.

This places a condition on a proposed first record. Something can look
finished locally while the rest of the system keeps moving through
distinct configurations. The information about age need never appear
on the display.

## The general argument

Let F be a permutation of states, D any fixed observation and S the
set of starts x for which

    D(x) ≠ D(Fx),     D(F^(n+1)x) = D(Fx)  for every n ≥ 0.

Then (x,n) ↦ Fⁿx is injective on S × ℕ. If two such histories meet at
different ages, run both backwards by the smaller age. One history
would now be about to switch, while the other has already settled.
The same state cannot give those two futures. At equal ages the
inverse recovers the starting state. This is `hidden_age` in
[the Lean file](KnotRegister.lean).

The proof covers any number of display values. Only a genuine change
counts. Retaining a value that was already visible need not cost a
single additional state. The theorem distinguishes ages in the full
state. It supplies neither an efficient clock reader nor a duration in
seconds. Its hypotheses already include an order of steps.

A finite reversible system cannot sustain the switch indefinitely.
Even an infinite system faces a restriction. Under any stationary
probability law, every measurable set of these starts has probability
zero. The event of ever visiting that set is the disjoint union of a
visit now and a visit strictly in the future. By
stationarity the latter has the same probability as ever visiting.
The difference is zero. This also excludes a visit at any countable
step almost surely. Special preparations remain possible.

The earlier [finite write bounds](AutoWrite.lean) and
[preparation costs](RECORD_HOLD.md) address finite lifetimes. A
long-lived physical memory can eventually fail or be rewritten. Those
cases escape the infinite-lifetime conclusion.

## How a passive reader can keep the past

The [reversible tree](RECORD_KNOT.md) has two fields A and B and the rule

    (A,B) ↦ (B, A XOR neighbour_parity(B)).

Both fields initially equal an unknown field x. Write bₜ for B at the
root after t steps. A reader that waits too long faces the
[recovery deadline](KNOT_RECOVERY.md). What can a reader present
from the start do?

The stream bₜ can be any binary sequence. At step t, bₜ is the XOR of
the initial values within distance t. Put b₀ at the root and place
bₜ₋₁ XOR bₜ at one selected site on each successive shell, leaving all
other sites zero. The shell parities telescope. This realises even an
infinite sequence from a single initial field. The law receives no
external stream. A sequence that eventually stays constant needs only
finitely many marked sites.

Give a reader a finite memory, always prepared in the same state. It
receives a label c(bₜ,bₜ₊₁) at each update. Each label acts by a fixed
permutation of the memory. The reader leaves the source untouched.
At readout we may inspect the memory and current root signal.

**The initial bit can be recovered arbitrarily late exactly when the
label tells us whether the signal changed.** A single extra bit is
sufficient. With a blank register m₀ = 0, use

    mₜ₊₁ = mₜ XOR bₜ XOR bₜ₊₁,       b₀ = mₜ XOR bₜ.

If a change i → j and a repeat k → k share a label, k is one of the
two endpoints. Choose p as a common multiple of the permutation orders
of this label and of the repeat at j. Start at i, spend the intervening
steps at k, and arrive at j at step p. Compare with a stream constantly
equal to j. Both memories return to blank at step p. Both streams can
stay at j forever. Even the entire later movie at this port is
identical, although the initial answers differ.

This covers a recorder driven only by the old bit or only by the new
one. It relies on a binary source, finite memory and reversible updates
for each input. An ordinary irreversible device that stores the first
sample and ignores all later ones can behave differently.

### What was actually stored?

For a fixed decoder that must be right forever after some finite
warm-up, the guarantee must hold from the beginning. Freeze any prefix
by continuing with a constant signal. The repeated label eventually
returns the finite register to its state at the end of that prefix.
The same decoder must then give the same answer.

In particular a finite register read **alone** cannot do this for all
sources. At the beginning its blank is identical for both answers.
With one bit and access to the current signal, the XOR update above is
forced. A different blank merely changes the decoding convention. In
coordinates (source, m XOR b) the joint evolution is the original tree
and a fixed bit. This memory preserves a relationship that was already
present at preparation. It requires no later timestamp.

## A reversible device that writes a separate bit

Now allow a controller with its own reversible dynamics F, prepared in
a set S independently of the source. Each step a one-bit cell receives
the controller reading and the old source bit. The pair selects a
permutation of the cell. The cell starts at zero. It must equal b₀
after one update and at every later step, with no access to the source
at readout.

This is possible exactly when **the set of controller readings at
preparation is disjoint from every later reading across all allowed
starts**. For necessity, try a source constantly equal to one. On a
start reading the cell must go from zero to one. On any later reading
one must stay one. A single permutation cannot do both for the same
input. For sufficiency, XOR the source into the cell on a start
reading and leave it alone otherwise.

The controller now has a one-time distinction. Its complete state
determines its age by the general argument above, even for a source
whose value agrees with the blank. The set of allowed controller starts
has stationary probability zero if measurable. These exact conditions
apply to this controller architecture.

### The same write in both directions

Use a second copy of the tree as the controller, initially blank
except for a root mark in both fields. Watch one neighbouring site. It
is dark at preparation and lit at every nonzero step in either direction.
On each edge of the history, open the gate if that neighbour is dark
at either endpoint. The bit to copy is the old B at the data root,
which equals the new A. Both ingredients are local and unchanged by
reversing the edge and swapping A with B.

The joint map advances the two trees and XORs the specified bit into
the cell when the gate is open. Its inverse undoes the same XOR and
rewinds both trees. Starting from the same matched preparation, the
cell contains x(root) at **every nonzero integer step**, positive and
negative. This includes a genuine permanent switch on either branch
when x(root) is one.

The special controller preparation supplies the temporal origin.
The update law selects no preferred orientation. We have exhibited a
way to write a durable bit locally, with the evidence of elapsed age
spreading elsewhere. Why a universe would supply the required initial
order, or how approximate writing might become typical in a stationary
environment, remains open. No thermodynamic or cosmological law was
assumed or derived.

## Checks

[Lean](KnotRegister.lean) and [audit](check-knot-register.sh) cover
arbitrary root streams, the joint inverse, the sensor criterion,
binary uniqueness, the age and probability results, the controller
criterion and both time directions. [Finite checks](test_knot_register.py)
exercise all 256 binary gate and decoder pairs with a zero blank,
small permutation readers, prescribed signals and an independent
one-site trigger. The finite tests illustrate the universal proofs.

[Memory with occasional errors](KNOT_WINDOW.md) removes the separate
trigger. It shows how three successive readings recover the original
bit and gives the exact state cost of carrying an additional message.
