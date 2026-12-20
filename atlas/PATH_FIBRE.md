# Exactly how much an infinite record leaves open

Consider any [triple detector](TRIPLE_SENSOR.md) with 2^b = 2n, where n is
the number of binary sites and b the number of recorded bits. Each step
changes exactly one site. The observer sees the b-bit label after every
step including the start. It does not see site identities or reset tags.

**Every possible infinite sequence of readings is consistent with exactly
2^(n−b) hidden histories.** At each step those histories occupy all the
states with that label, once each. Identifying the history requires exactly
n−b more bits, even if they can be computed from the entire hidden trajectory.

| Sites | Label bits | Compatible infinite histories | Extra bits |
|---:|---:|---:|---:|
| 8 | 4 | 16 | 4 |
| 16 | 5 | 2,048 | 11 |
| 64 | 7 | 2^57 | 57 |

The statement quantifies over any encoder satisfying the hypotheses,
including the [nonlinear example](LOOP_SENSOR.md). It counts possibilities.
A probability law or additional dynamical constraint could favour some paths
or rule them out.

## Proof

A fibre is the set of states with one label. Around any state take the
[double star](FOURTH_BLIND.md) of 2n offsets. Each label occurs once.
For a fixed target label, mapping a target state and an offset to the
corresponding centre is a bijection because applying an offset twice undoes
it. Hence each fibre has size 2^n / (2n).

The neighbour labels alternate between a set and its complement along
every edge. Connectivity of the cube and absence of self-loops imply
that states with the same label offer identical next labels. Each legal
next label chooses exactly one neighbour. This works backwards too.
Every initial candidate therefore extends uniquely through the entire
sequence, and distinct histories never merge.

[Lean](PathFibre.lean) checks the count, path lifting, bijection at every
step and exact additional bit budget. The latter allows arbitrary encodings
for a given visible history. It does not guarantee that a particular set
of physical measurements supplies those bits.

## Which interventions matter?

Choosing a feasible next *label* based on the visible history preserves
every candidate. The same sequence is feasible from each starting state,
though the physical site realising a step may differ. This follows for any
such policy by applying the theorem to the resulting stream.

Choosing a named *site* is a different experiment. In the eight-site
nonlinear example, flipping site zero splits eight of the sixteen initial
fibres into two groups of eight. The other eight fibres stay intact.
[Tests](test_slip_path_fibre.py) check all 128 directed label transitions,
four adaptive policies over 100 steps from every label, and the site control.

Run `sh atlas/check-path-fibre.sh` and
`sh atlas/check-tests.sh -p 'test_slip_path_fibre.py'`.
