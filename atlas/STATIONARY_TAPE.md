# A recoverable history with no internal age

A tape has one independent fair bit at every integer address, extending without bound in both directions. A reader looks at address zero. Each update moves the contents of address i+1 to i. This is the classical two-sided Bernoulli shift.

## What the reader can recover

The update is invertible and preserves the joint probability law. The theorem `words` assigns every specified n-bit reading sequence probability 2⁻ⁿ. Thus each next reading is a fair bit conditional on any finite observed prefix. Someone with the entire starting tape could predict it exactly.

After n updates, addresses −n through −1 contain the first n readings in order. The proof `recover` works for every tape. The decoder is given n. The theorem `finiteMemory` shows that any finite summary sufficient for exact retrieval on all tapes at that horizon has at least 2ⁿ possible states.

## Why history does not supply a clock

Suppose a measurable natural number attached to the current state strictly increased at every update almost surely. After k+1 updates it would exceed k almost surely. By stationarity, the probability of reading exactly k must therefore have been zero at the start too. This holds for each k and their countable union is the whole space, a contradiction. The Lean theorem `noAge` applies to every probability-preserving update, including ones with hidden variables.

Reflection i ↦ −i preserves the tape law, fixes the reader's present bit and exchanges the forward update with its inverse. The observation process has no statistical preference between those two directions. A chosen starting point and direction tell an observer which addresses to call the past. An external log can count readings from that origin.

## Why this matters for registration

This construction complements [stationary capture](STATIONARY_CAPTURE.md). A stationary system can expose indefinitely many fresh observations with exact retrospective access. The tape already contained those values. The shift itself creates no new copies and designates no first observation. Readable history alone therefore cannot establish permanent record formation, an intrinsic age, or thermodynamic irreversibility.

A finite ring of n independent bits reproduces every word probability through n readings. The next reading repeats the first. The exhaustive controls check this for rings of one through nine bits. A finite window cannot by itself establish unbounded underlying storage.

[Lean source](StationaryTape.lean) · [Finite controls](test_stationary_tape.py)

Run `sh atlas/check-stationary-tape.sh` and `python3 -B -m unittest atlas.test_stationary_tape`.
