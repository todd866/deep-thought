# How much memory lies behind an alternating clock?

A two-state machine can replay the clock 010101…. In the example below
any deterministic machine replaying the full sequence of triples needs
at least twelve states. The full sequence can be replayed by cycling
through twelve states, so the lower bound is attained.

## A reversible machine with no ongoing input

Replace the external streams of [continuous history](CONTINUOUS_HISTORY.md)
with a permutation F on driver states q. Each state emits two bits m(q)
and c(q). Two register bits x,y evolve with the driver.

    (q,x,y) ↦ (F(q), x ⊕ m(q), y ⊕ c(q))
    raw output = (x, x ⊕ y, y ⊕ c(q))

Recover the preceding driver with the inverse permutation and undo the
same XORs. The parity of a triple is the clock bit c. The XOR of the first
entries in successive triples recovers the computation bit m. Thus any
reversible state machine with a binary readout can be embedded here.
Its program and initial state are specified before the first step.

## Why a cycle can double

Suppose the driver's first return takes n steps. Each register has
accumulated the XOR of its labels over the cycle. If both have returned,
the joint first return is n. Otherwise one further traversal cancels both
offsets and the joint first return is 2n.

For the concrete driver, advance one position around a six-state ring.
Emit m = 100100 and c = 010101. The first register toggles twice and
the second three times. After six steps the driver has returned and the
second register has flipped. After twelve steps everything has returned.

## Why a smaller simulator cannot fake the record

Assume distinct driver states have distinct future streams of label pairs.
This holds for the example because two consecutive pairs identify the
position. The future raw stream recovers those labels and its first two
entries within one triple give x and x ⊕ y, determining both registers.

If a deterministic simulator ever revisits a state, both futures must
agree. Hence the original joint states must agree too. Reversibility
cancels their common prefix, giving a return to the initial state.
Until the first return every simulator state must therefore be distinct.
The simulator itself need not be reversible. If the driver never returns
and its label futures distinguish states, no finite deterministic simulator
can reproduce the full stream forever.

This counts states for autonomous exact replay. External time indices,
random sampling and approximation are outside the bound. A discrete
update is assumed. The model leaves the origin of that update open.

[Lean proofs](AutonomousTrace.lean) cover the update, decoder, first returns,
simulator lower bound and six-state example. The [exhaustive test](test_autonomous_trace.py)
checks all 3,844 pairs of binary words of lengths one through five,
including raw periods for primitive pairs. Run atlas/check-autonomous-trace.sh
and python3 -B atlas/test_autonomous_trace.py from the repository root.
