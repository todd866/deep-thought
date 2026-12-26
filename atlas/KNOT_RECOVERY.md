# A deadline for reading the past

A reader monitors every site out to radius 9. At step 10 it can recover
the original central bit exactly, on any background. If it starts at
step 11, even a perfect recording of both channels at all 39,365 sites
for the rest of the future cannot guarantee recovery.

The whole system remains reversible. The deadline belongs to the
reader. Two possible pasts differ on just two neighbouring sites. The
difference propagates away faster than the reader can reach it.

## What the reader knows

Use the [four-neighbour tree](RECORD_KNOT.md). Each vertex stores two
bits. For fields A and B and neighbour parity N the simultaneous rule is

    F(A,B) = (B, A XOR N(B)).

Choose a reference vertex o and prepare (x,x). The field x is unknown.
The reader knows the graph, rule, origin, elapsed step count and which
channel is which. It observes passively, with no earlier records.
The target is x(o). The observation starts at an integer step t ≥ 1.

| First step t | Smallest sufficient radius | Fewest sites in one snapshot |
|---:|---:|---:|
| 1 | 0 | 1 |
| 2 | 1 | 5 |
| 3 | 2 | 17 |
| 4 | 3 | 53 |
| 5 | 4 | 161 |
| 10 | 9 | 39,365 |
| 11 | 10 | 118,097 |

Two different optimisations give these columns. The radius allows the
entire future movie inside a fixed ball. The site count allows a single
snapshot with sensors anywhere, including far outside that ball.

## Why waiting fails

Take any x and flip o and one neighbour in both initial layers. This
operation is its own inverse. The two preparations have opposite
answers to the reader's question.

Measure distance from the nearer endpoint of that edge. At step t
the first fields differ exactly at distance t−1 and the second fields
exactly at distance t. To see why, each endpoint has the other endpoint
and three outward neighbours. Every subsequent site has one inward and
three outward neighbours. Three copies count as one under XOR, so the
two shells advance by one level at each step. Linearity makes the
difference independent of the background.

Consequently every observation at distance strictly less than t−1 from
o agrees in the two histories. This holds simultaneously at every
positive step. Even an expanding reader that stays strictly behind the
inner shell misses the distinction. For a reader of fixed radius r,
exact recovery from the whole movie is possible **if and only if
t ≤ r+1**. The converse uses just the first frame.

There is also a probability statement. Under independent fair initial
bits, flipping that fixed pair preserves the probability law, fixes the
entire late movie and exchanges the two root values. Conditional on the
movie, the bit remains fair almost surely. This follows by pairing each
measurable observation event with itself under the flip. The probability
argument is on paper. The pointwise symmetry and deadline are in Lean.

## How to read the bit in time

Write n = t−1. At every site within radius n, read A if the site's
distance from o has the same parity as n, and B otherwise. XOR those
bits. At step two, for example, use B at the root and A at its four
neighbours. The neighbour contributions cancel, leaving the starting
bit.

The same cancellation works at all radii. Summing neighbour parities
over alternate shells cancels the interior contributions in pairs.
The remaining outer shell cancels the new boundary in the next decoder.
Iterating this identity recovers the initial B(o) even when the two
initial fields differ.

## Why distant sensors cannot do better in one frame

The ball has 2·3ⁿ−1 sites. Suppose a reader skips one of them, s, and
adds fewer than 3ᵗ exterior sites anywhere. It can inspect both bits at
each chosen site. For every matched preparation there is another one
with the opposite initial root bit, identical readings at all chosen
sites and just the designated channel at s changed inside the ball.

Here is the construction behind the lower bound.

1. Specify a desired snapshot on the ball and the exterior probes.
   Extend it arbitrarily and run the reversible rule backwards t steps.
   This can leave the two initial layers different.
2. Choose a word of t ternary digits. At each vertex pick one of three
   outward children according to a digit, using three of the four at
   the root. Each exterior probe excludes at most one word by its last
   t edges. Fewer than 3ᵗ probes leave a word available.
3. Repair disagreements in the initial layers successively outwards.
   For a difference first appearing at depth k, send it down the
   chosen word in the first output channel and evolve that correction
   backwards. It fixes depth k without disturbing earlier repairs.
   At observation its support misses the ball and every chosen probe.
4. Stop beyond the finite backward cones of all requested sites. Make
   the initial layers equal everywhere else. The requested snapshot
   survives unchanged. Apply this construction to a snapshot with
   exactly the designated bit at s flipped. The XOR decoder changes
   the original answer.

Thus even allowing arbitrary decoding functions, no smaller set of
sites suffices. The count measures spatial support. A device that
directly measures the joint parity returns just one bit. The theorem
assigns no work, heat or entropy cost to such a device.

## When a whole movie hides more than one frame

Suppose a sensor shows only whether either channel at a site is on.
Compare the all-one fixed point with a preparation that has two
adjacent holes in the all-one background. The holes travel in disjoint
shells from step one onwards. At least one channel is on everywhere,
forever, in both histories. Even the global movie from step one misses
a difference that a single channel at the root reveals at step one.

## What this says about an arrow of time

With a guaranteed blank background the seed can be read at the centre
forever. On an unknown background the same law transports the evidence
needed to disentangle it. A local record can become inaccessible while
the global inverse remains exact. The exponential cost comes from the
branching tree. The mechanism needs locality and a limit on observation.

The preparation is symmetric under exchange of the layers. Reversing
the evolution exchanges them, so the same deadline holds on the other
branch with the channel labels swapped. This leaves open why there is
a distinguished preparation or temporal orientation, and how a
persistent local memory might form before its evidence escapes.
The model assumes neighbouring steps and a tree. It does not derive a
Big Bang, a thermodynamic arrow or a literal topological knot.

## Verification

[Lean proofs](KnotRecovery.lean) and [audit](check-knot-recovery.sh)
cover the decoder (`recover`), snapshot construction (`prescribe`),
indistinguishability and optimum (`blind`, `necessary`, `minimum`,
`sufficient`), travelling holes (`moving_holes`), escaping difference
(`escapes_reader`), movie criterion (`deadline`) and OR example
(`hidden_history`). [Decoder](knot_recovery.py) and
[finite checks](test_knot_recovery.py) include direct evolution,
inverse impulses and exact binary ranks with scattered exterior probes.

[A permanent switch carries a clock](KNOT_REGISTER.md) asks what a
reader present from the beginning can keep. It gives an exact
criterion for a finite reversible reader and a separate construction
that writes a lasting local bit in both directions.
