# What stays fixed while the relationships change?

The [four-member model](TURNOVER.md) stores one bit in the common parity
of its triangles. There is a limitation to its simplest repair rule.
After the first arrival, applying that same rule reproduces every link
exactly. Member turnover alone can disguise a frozen pattern.

## Two different bits

Each member sees the three links meeting it. Count their dark links modulo
two. After one common repair, all four members obtain the **same local bit**.
Either value can accompany either value of the **collective bit**, which
counts dark links around a triangle. No member can infer that collective
bit from its own three links alone.

Now let each survivor remember its local bit from before the loss. When a
new member arrives, compare the two remaining links. If the remembered bit
was one, make the new link dark when those two differ. If it was zero,
reverse that convention. The newcomer can compute the next local bit from
the three links it receives.

Every arrival then has three simultaneous effects.

* All three replaced links reverse colour.
* Every member's local bit toggles, including the bit read by the newcomer
  relative to its predecessor.
* All four triangle parities remain unchanged. Each affected triangle
  contains two reversed edges.

The group has an event counter modulo two and a separate persistent
memory. The counter needs an ordered sequence of arrivals. No duration or
external synchronising pulse is supplied. This does not derive time itself.

Starting from one organised configuration, the turnover order can reach
all eight configurations of that collective class and none outside it.
Replacing everyone exactly once returns the link pattern to its starting
point because each link reverses twice. This is a reversible change of
link values. The model says nothing about reversing physical replacement.

## Where the rule comes from

Score a two-input binary rule by how often changing one input changes its
output across the four edges of its input square. The only full scorers
are XOR and its complement. They are exactly the shared rules that
reproduce the surviving triangle's parity from every input. The local
score never refers to a triangle. From every truth table a maximum can
be reached by at most two single-entry edits without losing score.
Copying one input is a plateau where a neutral step is necessary.

This identifies a local criterion compatible with collective memory.
It does not establish that selection favours the criterion or that separate
learners agree. Mixed conventions fail. A common first convention is
assumed and the switch to retaining a bit is supplied by the model.

## A failure of repair

The moving rule also preserves disagreement between triangles. It cannot
heal an initially disorganised graph. Its cached bit and the surviving
links together encode the lost edge, so this rule retains information
that the original erasure model discarded. The fixed rule can establish
order in one step. Continued motion requires a different use of memory.
How a group detects the need to switch back to repair remains open.

[Lean](Convention.lean) checks the local criterion, rigidity, synchrony,
conservation and reachability. [Exhaustive tests](test_cached_turnover.py)
check all 64 graphs and every complete replacement order.
Run `sh atlas/check-convention.sh` and `sh atlas/check-tests.sh -p '*turnover.py'`.
The local rule and mixed-convention controls run with `sh atlas/check-tests.sh -p test_convention.py`.
