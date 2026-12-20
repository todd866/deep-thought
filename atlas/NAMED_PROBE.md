# What counts as an individual?

## BioSystems handoff

A population can explore many ways of living together. Suppose one pattern of
interaction helps the population restore the conditions that make that very
pattern possible. Members can come and go while the relationship persists.
At that point it becomes reasonable to ask whether the relationship itself
has acquired a history, a vulnerability to damage and a capacity for repair.
That is a candidate origin of biological individuality.

The central question for the programme is how a population comes to maintain
a distinction for itself. An observer's ability to compress its behaviour
leaves that question open. A single component could already have a rich
internal state. The distinctive contribution of a population would be a
relationship that outlasts the participants and recruits their replacements.

## What the mathematics contributes

In the [eight-site example](LOOP_SENSOR.md), 16 internal states share a
reading. A single site flip chosen from the reading separates them into
two groups of eight. It reveals whether sites 6 and 7 differ. Any sequence
of named flips produces identical readings within each group, even when
later choices depend on previous readings. Identical histories give the
same next choice, so the fixed-sequence result applies at each prefix.

[Lean](NamedProbe.lean) proves that the present reading and one relation
suffice to predict all subsequent readings under these interventions.
The three remaining bits can vary freely. This is a statement about
functional equivalence under a specified set of actions. The encoder
and actions are supplied by us. Nothing in the proof selects or repairs them.

## Next research criterion

Give a population two possible collective states under the same external
conditions. Ask whether each can recruit replacements and recover its own
organisation after damage through complete gradual turnover. Compare with
a control preserving the same individual capabilities and resource budget
while scrambling who responds to whom. Check that the environment, update
schedule and repair rule do not store the target state. Track whether the
population restores the interactions needed for its next recovery. Merely
preserving a label under a fixed externally maintained rule falls short.

This would test one proposed mechanism of collective continuity. It would
leave the historical origin of life and the necessity of populations open.

Run `sh atlas/check-named-probe.sh` and
`sh atlas/check-tests.sh -p 'test_slip_named_probe.py'`.
