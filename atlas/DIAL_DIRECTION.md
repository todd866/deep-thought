# How much memory does a direction reader need?

A reversible dial has 2n ticks. Two sensors each light for half a turn. The first starts at zero and the second at m, with 1 ≤ m ≤ n/2. A sample advances or retreats d ticks, 1 ≤ d ≤ n. The reader knows the wiring and receives samples in order. The starting position is unknown.

Each sensor alone admits a mirror explanation for its entire history. For a sensor starting at a, reflect tick x to 2a+n−1−x modulo 2n. Every reading survives and every step reverses. Lean checks the zero-offset mirror. Changing the origin gives the other.

Together they read 10 → 11 → 01 → 00 → 10. This is the familiar quadrature encoder principle. The [phase register](PHASE_CARRY.md) motivated the question. Here the dial is finite and the second sensor is an added resource.

## The speed boundary

Every changed pair identifies direction exactly when d ≤ m. A step can then cross at most one boundary. For d > m, start at n+m−d and go forward, or start at m and go backward. Both give 11 → 00. On a twelve-tick dial with m = 2 and d = 3 these are 5 → 8 and 2 → 11.

On paper, exactly 2 max(0,d−m) + 2 max(0,d−(n−m)) forward starts have an ambiguous **changed** pair. Crossing two boundaries skips an entire intervening cell of width w, leaving d−w possible starts when positive. Each width occurs twice. The two opposite cells are translates by n, so the reversed pair is also possible. A step of at most n cannot cross three boundaries. Longer histories may resolve the ambiguity.

## A change signal buys one bit of memory

At a guaranteed change within the speed bound, compare the previous first bit with the current second bit. Equality means forward. The same current reading could have either neighbour as predecessor, so zero memory fails.

If the reader must also report repeats, it needs all four previous labels whenever all repeats and neighbour transitions are allowed. Adjacent prior labels can lead to the same current label by staying or moving. Opposite prior labels can reach a common neighbour from opposite directions. Every pair therefore needs distinct memory. Keeping both bits suffices. This full transition set occurs for d < m. At d = m some repeats disappear, and at d = m = n/2 every sample changes.

The change signal can itself cost memory. The saving concerns the reader given that signal. A repeat means the display stayed the same while the dial moved. This distinguishes motion relative to an ordered record and assumes the record already has an order. It supplies no thermodynamic arrow.

[Lean](DialDirection.lean) and [axiom audit](check-dial-direction.sh) cover decoding, asymmetry, ambiguity, reflection and the two memory statements. [Enumeration](test_dial_direction.py) checks both sensors and the counts through 80 ticks.
