# Reliable control through differences

An action a supplies a signal A(a) in a finite abelian group. Any disturbance
d in a subgroup D can then be added. The reader receives the sum alone.
An achievable message must decode correctly for every allowed disturbance,
using an action selected before that disturbance.

Each action reaches one translate of D. Two translates are identical or
disjoint. Thus the exact number of robust messages is the number of distinct
translates reached, equal to the total number of reachable outputs divided
by |D|. Lean proves the counting identity, an upper bound for arbitrary
encoders and decoders and attainment by selecting one action per translate
and reading its quotient label. This is ordinary coset counting. If the
disturbances do not form a subgroup, partial overlaps can invalidate it.

## What changes when the disturbance is shared?

Across n+1 channels with values in G, an arbitrary common offset leaves
exactly |G|^n distinguishable messages if all inputs are allowed. Send zero
on the reference channel and subtract its reading from every other channel.
Allowing an arbitrary offset vector instead leaves only one guaranteed
message. These are worst-case results. No probability law is assumed.

The differences can themselves run any sequence of reversible gates. Change
coordinates from the physical word to the reference and n differences.
Apply a gate to the differences, add an arbitrary new offset to the reference
and transform back. Each specified step is invertible. Lean proves that
the logical program runs exactly for every offset sequence.

A deterministic reader may choose one coordinate per step from the entire
past transcript. For any prescribed transcript there exists a sequence of
offsets giving exactly those readings, without altering the logical result.
The quantifiers matter. Different readers can require different offsets.
No distributional secrecy follows. Reading two channels together can reveal
a difference immediately. The construction assumes the gates and their
implementation. It demonstrates no physical selector or free will.

See [route dimension](ROUTE_DIMENSION.md) for independent possibilities and
[the six-site witness](PAIR_WITNESS.md) for a different, quantum example of
what becomes accessible when the readout keeps relationships between values.
Run atlas/check-shared-offset.sh and python3 -B -m unittest atlas.test_shared_offset.
