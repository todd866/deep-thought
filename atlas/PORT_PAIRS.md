# A clock from two undirected pairings

Take a set of ports. Pair each port with a different port at the same
site (R). Also pair each port with a different port across a link (S).
Both maps undo themselves. A site has two ports, links may be parallel,
and a link may join the two ports of the same site. There is no initial
port, preferred orientation or elapsed duration in these data.

## What the geometry supplies

Starting with one port, cross its site and follow the link. This gives
F = S ∘ R. Interchanging the two operations gives its inverse. On a
finite network each connected component is an alternating circuit
with two senses of traversal. At a contact between two sites, knowing
which port one entered determines how to continue.

[Lean](PortPairs.lean) proves that even on an infinite set of ports,
a traversal never reaches its reflected starting port. An even distance
to the reflection would require a port paired with itself at a site.
An odd distance would require a port linked to itself. Both are excluded.

Consequently a binary label exists that flips across either pairing and
is conserved by the two-part step. Choose one of the two opposed orbits
in each component to carry each sign. This choice can be reversed. The
proof is set-theoretic and gives no locally measurable preferred arrow.

## Memory supplies an age reference

Give each of m distinct messages one designated blank starting port.
For the next N visits it must be readable at every visited site. Both
ports at a site show the same label. There is no special reset rule.
Then the exact minimum number of sites is

    m N + ceil(m / 2).

In fact every device satisfying these conditions admits an exact
site-based age assignment on the promised visits. Assign age i to the
site reached on visit i. If two visits shared a site, the visible
messages would agree. They would then have the same preparation.
Revisiting the identical port would put a blank inside the promised
interval by reversing the shorter path. Reaching its partner is
impossible by the direction result. Therefore age is unambiguous.
The decoder may require the whole map and the designated starts.
The message on its own need not reveal its age.

This accounts for m N visible sites. Blank starts require distinct ports,
two per blank site. For attainment, pair messages on rings of 2N+1 sites,
one blank and N sites per message. Prepare the two messages at opposite
ports of that blank. An unpaired message gets its own N+1 site ring.
The Lean constructions use alphabets Bool × A and (Bool × A) ⊕ Unit,
covering even and odd sizes up to renaming.

## A limit of the previous oscillation result

The [minimum mirror clock](AGE_MIRROR.md) allowed fixed points of the
site or link reversal. An exact dial there could count up and down using
2N states per message. Here even the N visible sites alone require 2N
ports per message, before any blank. The two minima belong to different
models. The extra restriction removes the turning point that produced
the forced palindrome. No additional ports are required to assign age
once a store made from these pairs exists.

Distinct labels matter. In a three-site ring, leave a blank in either
direction with both remaining sites showing A. Each displayed site is
first in one direction and second in the other. The two preparations
cannot share an exact site-based age decoder. This is a test of what
information survives merging labels.

## Scope and checks

Alternating the two pairings is a traversal convention. The geometry
determines the two continuations conditional on a port and that convention.
It does not explain actual motion, a duration per step, how a write
is prepared, or why physics should choose such a network. See also the
[clockless comparison](CLOCKLESS.md).

Run atlas/check-port-pairs.sh for 23 audited Lean results. Run python3
-B -m unittest atlas.test_port_pairs for all link matchings up to five
sites, six small capacity cases and the merged-label counterexample.
