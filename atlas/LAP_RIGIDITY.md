# What a clock can hide between readings

A clock with twelve labels, eight ticks per lap and a four-tick pulse needs 48 states. Two optimal designs can give exactly the same readings for every pulse history. In one the pulse leaves memory still. In the other each pulse tick advances around four positions within the displayed label. Every position changes on every pulse tick, yet the display stays fixed. By the end of the pulse the internal position is back where it started.

The [recurring clock](LAP_LOOP.md) model specifies the update sequence. The start of the w-tick pulse can be any of the first w offsets in each p-tick lap. U and V are the silent and pulse permutations. A fixed reader reports the lap modulo L, with L ≥ 2. Here p ≥ 2w and w ≥ 1. All counts concern writer states.

## Which hidden differences can persist?

Let d = p−w. At the minimum Ld states, every state can be identified by two observations.

1. What label does it display?
2. How many successive silent updates would first change that label?

The second is a counterfactual experiment. It can require supplying silence outside the allowed input schedule. For every label and every delay from 1 through d, a pulse at the start of the lap supplies a state with exactly those observations. No two pairs can name the same state. At minimum size they exhaust the writer.

In particular every allowed start with a given label must be the same state. An immediate pulse from such a start leaves the label with exactly d quiet ticks remaining. That pair identifies one state, and the pulse is invertible. This rules out hidden distinctions at lap boundaries even across different histories and different turns of the clock.

## The half-lap case

When p = 2w, the latest pulse permits w consecutive readings of the current label before any signal update. Thus the initial state already has the largest possible quiet delay, w. An immediate full pulse returns it to precisely that state. Moving the pulse later establishes the same identity at each position. Consequently

    V^w = identity       and       read(V x) = read(x) for all x.

Conversely a clock built to hold still under signal can substitute any permutation satisfying these conditions. The reader cannot detect the intermediate motion and the whole pulse leaves no residual change. For w = 4 and two labels on the standard eight-state ring, exactly 256 pulse permutations work. The [tests](test_lap_rigidity.py) inspect all 40,320 permutations in this example. Gemini independently derived the half-lap argument.

## Exact cost of a persistent register

If every label must admit M distinct internal states at lap boundaries, the minimum is

    L × M × (p−w).

For each label, send a full pulse immediately from each of the M possible starts and follow the d quiet positions. Different positions have different times to a label change. At the same position, reversible updates preserve distinct starts. This accounts for all LMd states. A Cartesian product of the optimal clock with an untouched M-valued register attains the bound.

One persistent bit thus takes the twelve-label example from 48 to 96 states. This counts alternatives in the permitted initial conditions. The matching construction retains a supplied value. It does not learn a bit from pulse timing, assign an energy cost to erasure or explain the physical origin of the updates.

Run [the Lean checker](check-lap-rigidity.sh) for [the proofs](LapRigidity.lean) and `python3 -B -m unittest atlas.test_lap_rigidity` for the simulations. The proof uses the [earlier existence theorem](LapLoop.lean) for the base clock and `carry` for the independent register.

[Programming by pulse timing](LAP_PROGRAM.md) shows how to update the retained register at the same state cost.
