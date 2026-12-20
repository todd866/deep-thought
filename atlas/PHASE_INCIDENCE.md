# Which group can read a collective phase?

The [central exchange construction](PHASE_ENSEMBLE.md) works on arbitrary finite connected networks. A chain suffices. More generally, the smallest group that can recover the signal is exactly the connected component of its starting vertex.

## Model

Start vertex a at phase z and all others at 1. For each edge e draw an independent uniform unit complex number gₑ. Multiply the phase at its source by gₑ and at its target by its inverse. Edge orientation specifies the sign of the rotation. Each vertex reports its final phase. The observer has no access to the draws, initial states or intermediate readings.

For instance, on a three-vertex chain the outputs are (zu, v/u, 1/v). Their product is z. If the middle vertex is omitted, replacing z by w and u by uz/w leaves both visible endpoints unchanged and preserves the distribution of the draws.

## Sharp criterion

* Observe the whole starting component. Multiplication cancels each edge with its inverse and recovers z exactly, for any edge settings. This works even with unobserved disconnected components.
* Miss any vertex b of that component. A compensating rotation can be routed from a to b. Intermediate rotations cancel. This matches every visible coordinate for any two initial phases. Translation invariance of the joint edge law makes all events on the visible coordinates equally probable for both phases.

The Lean theorem `criterion` proves the exact decoder equivalence, and `hidden` proves distributional blindness. The proof defines reachability by membership in every edge-closed set containing a. This is undirected connectivity. The theorem `route` composes single-edge transfers and permits traversal in either direction.

## A connected ring where hiding fails

Give every edge of a directed cycle the **same** random rotation. Each edge alone can still be uniform. Each vertex receives that rotation and its inverse, so the entire configuration remains unchanged. The starting vertex alone reads z. The theorem `sharedRotation` covers any network whose target list is a permutation of its source list.

This control violates joint translation invariance. Independent uniform draws suffice for the distributional result. The construction assumes an exchange law and a distribution of settings. It makes no claim that real oscillators spontaneously realise either.

[Lean proofs](PhaseIncidence.lean) · [Finite controls](test_phase_incidence.py)

Run `sh atlas/check-phase-incidence.sh` and `python3 -B -m unittest atlas.test_phase_incidence`. The tests compare exact output counts for every observed subset of all 75 labelled simple graphs on one through four vertices with a fixed starting vertex, plus a multigraph with a loop.
