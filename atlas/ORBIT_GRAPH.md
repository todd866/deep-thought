# An arrow that disappears under topological closure

Start with the [phase array](ORBIT_AGE.md). Each move adds one of two
known phase vectors. The reachable states form a set C. Forget the
starting label, move labels, ages and directions. Keep only membership
in C and undirected adjacency under the two phase translations.

**The graph determines a unique origin and an outward direction on
every edge. Its topological closure admits a continuous symmetry
exchanging any two states, including either end of any edge.**

## Recovering direction without an age label

The state X(t,k) records t moves, k of them enhanced. From this state
the two successors are X(t+1,k) and X(t+1,k+1). Every noninitial state
also has at least one predecessor. The origin is therefore the unique
vertex with at most two neighbours. This description uses only the
undirected graph. Each link changes age by one, and every state of age
t admits a walk of length t from the origin. The minimum walk length
is exactly t.

In OrbitGraph.lean, tip, walk, level and outward contain no reference
to the original age function. Theorems root, distance and recover verify
that choosing increasing graph distance reconstructs all original moves.
Two states at the same distance need not coincide. The graph does not
select a unique history or tell an observer which way to traverse it.

## What changes when all phase limits are included

Use the product topology of discrete phase coordinates. A point lies
in the closure when every finite set of its coordinates can be matched
by a reachable state. Give the closure the same undirected link rule.

The reachable set is closed under addition. For any reachable x,
choose M as the product of the first n periods. The reachable state
(M−1)x agrees with −x on those coordinates. Sending n to infinity
places −x in the closure. Continuity extends addition and negation
to the entire closure, making it a group.

For any two states x and y in this group the map

    z ↦ x + y − z

is continuous, is its own inverse, preserves undirected adjacency and
exchanges x and y. Theorems exchange and noInvariantArrow show that
every asymmetric relation invariant under all these symmetries is empty.
This statement concerns the unmarked completed graph. A marked origin,
a record of prior events or a specified drive can break the symmetry.

## A finite observation that exposes the issue

The state −drift is adjacent to zero in the closure and lies outside C.
For any finite choice of sensor coordinates choose an odd common multiple
M of their periods. The genuine transition from (M−1)drift to M drift
matches the apparent transition from −drift to zero on every sensor.
Both endpoints match together. Theorems phantom and finiteAlias give
this witness. The alias can occur arbitrarily late by enlarging M.

## Physical interpretation

The time asymmetry in this example resides in the boundary of the
reachable set. The boundary was supplied by allowing only forward
histories from a preparation. Removing arrow labels preserves that
information. Admitting every limit state erases the distinguished
boundary while leaving all finite coordinate projections unchanged.
This model makes the boundary assumption explicit. It does not derive
a physical arrow from reversible laws alone.

Run atlas/check-orbit-graph.sh and python3 -B -m unittest atlas/test_orbit_graph.py.
