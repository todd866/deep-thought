# Can a relationship outlive everyone who sustains it?

A group of four can maintain a distinction that no member can read from
all its own relationships. Every member can be replaced, and every
original link discarded, without losing the distinction. The same local
rule sustains either of two collective histories.

## What survives

Give each pair one binary relationship. Call the two colours light and dark.
A triangle has odd or even parity according to its number of dark links.
In an organised group every triangle has the same parity. The two possible
parities are the two collective states. Each has eight configurations.
Within either one, the three links visible to a chosen member can have
any of the eight patterns, exactly once.

Remove one member and erase its links. Each survivor now has two links.

**Form a dark link to the newcomer if those two links differ. Otherwise
form a light link.**

Each survivor acts on its own two readings. The newcomer brings no
record of the previous state. For example, if just one surviving edge is
dark, its two endpoints each make a dark link to the newcomer. The third
survivor makes a light link. All four triangles now have odd parity.

This works from any initial configuration. The first surviving triangle
selects the collective state. With just one dark edge initially, removing
an endpoint selects even parity and removing a different member selects
odd parity. Every later single replacement preserves the selection,
in any order, for arbitrarily many finite steps. Today's new links are
tomorrow's evidence for rebuilding the next set of links.

## Which assumptions carry the result?

* Of all 16 common deterministic rules on two ordered binary inputs, exactly
  two always work. They are the comparison above and its complement.
* Let all three survivors use either convention together at each arrival.
  In this more permissive model one complete sweep can reach any other
  configuration with the same parity. Thus every property invariant under
  **all** these choices is a function of the collective parity. This freedom
  need not hold under one fixed convention.
* Losing two members before repair leaves a single edge. Either collective
  state could have left that edge. No procedure using it alone can guarantee
  recovery. Four is the minimum for this triangle memory with single losses.
* Only known losses of incident links are repaired. A corrupted surviving
  triangle can propagate the wrong state. The graph assumes a newcomer can
  contact every survivor. The model supplies the comparison rule and the
  opportunity to connect. It derives neither their origin nor their cost.

## Why this matters for BioSystems

[The observer model](NAMED_PROBE.md) separated microscopic states by the
responses an observer could elicit. Here the participants themselves
recreate the conditions under which their organisation can continue.
Continuity resides in a relationship that repeatedly makes a new physical
copy of itself through local interactions. No original bearer need remain.

This is a finite example of collective memory under turnover. It leaves
open how a population could acquire the repair rule, maintain its own
boundary and recruit replacements without an externally supplied schedule.
It does not establish a historical account of abiogenesis.

[Lean](Turnover.lean) verifies formation, local repair, persistence, the
local information limit, routing, full-sweep reachability and uniqueness
of the invariant under the stated choices. [Tests](test_turnover.py)
cover all 64 initial graphs, 6,144 complete sweeps of organised graphs,
all 16 local truth tables and the two-loss control.

Run `sh atlas/check-turnover.sh` and `sh atlas/check-tests.sh -p test_turnover.py`.
