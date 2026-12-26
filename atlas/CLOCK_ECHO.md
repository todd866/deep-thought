# Reusing the detector while the clock runs forward

The [two-mark reader](MATCHED_DELAY.md) needs a prepared dial for each message. One way to recover that dial is to subtract exactly the digits that were added on its outward trip. The clock changes in the meantime. Here the return controls come from delayed copies of the clock's own finite prefixes.

## The return path

Number the k sites from 0 to n = k−1, with k at least two. A message launched at tick t visits site i at t+i and revisits it at t+2n−i. Give site i a copy of the first i+1 clock cells, independently ticking from a phase 2(n−i) ticks behind. This is a legal initial state because the prefix cycles in 3^(i+1) ticks. Each copy needs only its own prefix. The far endpoint needs no copy.

1. On the way out add each recoded digit modulo 2k+1.
2. At the far endpoint toggle a separate register bit for each recognised mark, then subtract the endpoint digit immediately.
3. On the way back subtract the digit supplied by each delayed copy. At site zero the last subtraction precedes the next launch.

Each returning control equals the corresponding outward control. The dial comes back with its **original** contents. A preparation error persists. A phase error in a copy can spoil cancellation.

For fixed clock phases this whole trip is an involution on the dial and output bits. With blank registers the output bits distinguish the zero and one snapshots after the dial has been restored. Reusing the same output bits accumulates parity. A second identical event cancels the first. Keeping an event history still requires somewhere to store it.

## Resource account

With one message per tick the round trip takes 2(k−1) hops. That many circulating dials suffice after pipeline preparation. There are k(k−1)/2 additional trits for the delayed prefixes in this construction. At k = 100 that is 4,950 extra trits plus 198 dials of 201 states each. Neither the copy count nor the total hardware is claimed optimal.

We assume a known clock trajectory, initial phase preparation, synchronous motion, and separate lanes for opposite directions. A prepared prefix is a classical system. This scheme does not supply a way to copy an arbitrary unknown quantum state. No heat or energy bound follows from counting gates or states.

## Verification boundary

[Lean](ClockEcho.lean) proves the timing of each delayed control, reversal of the scanned word, exact dial restoration, mark reporting, reversible output transfer, slot spacing and the prefix storage count. Run `atlas/check-clock-echo.sh`. The proof treats each flight independently. It does not formalise a complete simultaneous hardware implementation.

The [ring simulation](test_clock_echo.py) starts with messages in flight, each carrying the partial sum appropriate to its position. The slot entering site zero still owes its final subtraction. For lengths two through seven, the simulation checks each return and report over two periods, exact periodic restoration of the entire ring and copies, and cancellation of the output parity on the second period. Run `python3 -B atlas/test_clock_echo.py`.

[Phase and archive capacity](PHASE_ARCHIVE.md) counts the extra memory needed when the reader must recover the full sequence and its length.
