# When reversible memory forces an internal clock

Take a finite set X with one injective update F, an alphabet A, a
distinct preparation state for each message and a fixed display. At
preparation the display is blank. For each message it must show the
correct value at each of the next N updates. No requirement is imposed
on the display after those N steps. Assume N ≥ 1 for the interpretation.

## Exact classification

[Lean](PortTour.lean) proves that |X| ≥ |A|(N+1). At equality every
such device, up to relabelling its states, has the following form.

    (message, phase) → (message, phase+1)    when phase < N
    (message, N)     → (P(message), 0)

The display is blank exactly at phase 0. P is a permutation of the
messages. Every permutation is possible, including the identity. The
device can therefore iterate any chosen finite reversible operation
once per block. Minimality alone does not select a useful computation.

Why does a clock appear? No two preparations at different ages 0…N
can share a state. Reversing the shorter history would identify a blank
state with a displaying state. Equal-age collisions violate injectivity.
At equality these message and age pairs exhaust the state space. Each
last state must go to a preparation because every later phase already
has a predecessor. The theorem clock constructs phase as a function of
the internal state and proves that it increments modulo N+1.

This is an internal clock relative to a given discrete update. Only
the blank event is directly visible as a timing marker. No observer
is given the phase decoder. The proof neither derives the succession
of updates nor assumes an irreversible physical clock.

## If the device has s spare states

The theorem near_clock bounds the number of starting messages that
miss a return to the preparation set at one or more of the first k
block boundaries by k s. A first missed return must land outside all
mandatory blocks. An injective evolution allows each spare state to
account for at most one start at a given boundary.

The bound can be attained. Use s disjoint cycles with m ordinary
blocks and one extra state at the end of each cycle. At the first k ≤ m
boundaries, exactly k starting messages per cycle have encountered
the extra state. This example is a paper argument with finite tests.
A missed return need not be a visible error if the spare also looks blank.

## A deterministic implementation on the mirrored tree

The [random walk](BLANK_BRANCH.md) used a fresh colour at each update.
Here a state is a directed edge (u,v). At v, leave by the neighbour
immediately after u in a fixed cyclic ordering. The inverse takes the
previous neighbour. The display reads the side of u, blank when u is
the centre. Thus it uses the arrival port, which stores more information
than the vertex alone. The two centre-to-entrance states can label the
two orthogonal hidden phases in the earlier construction. Implementing
that joint basis remains an assumption.

On a tree, entering a child visits its descendants in order and returns
via the same edge. Induction from a leaf shows that every edge of a
subtree is visited in both directions exactly once per excursion.
With M vertices per side, there are 4M directed edges. After entering
one side in a blank state, the display gives its sign for 2M−1
consecutive steps. The next state is the opposite blank entrance.
This realizes equality for two messages and P = sign reversal.

At binary depth 12, M = 4,095. The 16,380-state device displays the
correct sign for 8,189 consecutive readings. This adds directional
state and changes the readout. A vertex-only readout from the earlier
model goes blank on returns to level one. The calculation counts states,
not the work or physical cost of constructing them.

## Checks

Run atlas/check-port-tour.sh for the 16 Lean theorems on finite stores.
The tree implementation is a paper construction checked separately by
python3 -B -m unittest atlas.test_port_tour. Tests cover both signs,
the inverse at every step, all directed edges, the vertex-only control
and saturation of the spare-state bound on example cycles.
