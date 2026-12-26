# Bounded counting error gives a clock even without a frame marker

Let Zₙ count zeros in the next n bits. Fix relatively prime integers
0 < p < q. Suppose the discrepancy Sₙ = pn − qZₙ remains bounded in
absolute value along almost every history of a stationary binary source.
The bound may depend on the history.

**The visible process has a measurable q-phase clock.** This does not
require periodic data, a known framing convention or finite internal
memory. It does require access to the history as a mathematical object.
The phase need not be recoverable from a specified finite prefix.

## Extracting phase from the record

For a bounded integer sequence let A be the least integer that eventually
bounds it above. Applied to Sₙ this is measurable, since eventual bounds
use only countable unions and intersections of finite-record events.
Write T for the one-step shift. Peeling off the first bit gives

    Sₙ₊₁(x) = p − q [x₀ = 0] + Sₙ(Tx).

Finite prefixes do not affect eventual bounds, hence A obeys the same
translation. The residue −A mod q advances by p each step. Multiplication
by the inverse of p modulo q gives a phase advancing by one. Stationarity
makes this phase uniform. Its zero-event has joint probability 1/q at
lags divisible by q, incompatible with the mixing limit 1/q².

In particular a mixing record of zero frequency 1/5 must have unbounded
absolute discrepancy almost surely. Boundedness is shift invariant, so
ergodicity rules out even an intermediate probability. This applies to
any arrangement of exactly balanced blocks of bounded length, even if
the sender varies their sizes and omits all markers. Only the two partial
blocks at the ends of an interval can contribute error.

## Keep the direction and remove the clock

Modify [the self-framed code](LOCK_FRAME.md). After its header insert
one digit 2+J, with probabilities ε, 1−2ε, ε for J = −1, 0, 1, where
0 < ε < 1/2. Leave all other digits intact. The added digit is nonzero,
so it cannot counterfeit or extend the zero-digit marker. It occupies
4, 5 or 6 ticks, readable up to the zero starting the payload. The
[decoder](lock_flex.py) removes it and uses the original payload reader.
If L was the old frame length, any 2(L+6)−1 clean ticks contain a complete
frame. The reader knows the format but may enter at any tick facing either
direction.

Draw frames independently with uniform payloads and independent J.
At a stationary origin weight each frame by its length before choosing
the offset uniformly. The finite chain of (frame, offset) states is
irreducible. From the start of a frame of length L+5 it can return in
L+5 steps, or via a frame of length L+4 in 2L+9 steps. Their gcd is one,
so the chain and its visible output are mixing. The two-sided history
shift is invertible.

Each frame contains exactly (L+5)/5 zeros, irrespective of J. Only the
count of 111 changes by J relative to the balanced frame. Expected counts
divided by mean length therefore give the same stationary triple law
(111 has probability 2/5 and 011, 110, 101 each have 1/5). No run exceeds
five ones. Exact balance on each frame has been relaxed.

Starting at a boundary, the discrepancy after m complete frames is
ΣJᵢ, with mean zero and variance 2εm. Its variance per frame can be
arbitrarily small and positive. The phase theorem rules out bounding
the cumulative error forever. No universal diffusion rate is claimed.

The payload rate is h log₂(Cₙ)/(L+5) for h chunks per frame. The limiting
rate with h=n remains 0.3704571988… bits per tick. Thus a decodable
direction and a clock phase separate even at asymptotically full payload
rate. The output still uses an ordered sequence of updates.

[Lean](LockDiscrepancy.lean) verifies existence and translation of the
least eventual bound, the modular identity and the single-frame moments.
[Audit](check-lock-discrepancy.sh). [Tests](test_lock_flex.py) cover all
cuts and orientations of a three-frame example across all 27 timing
choices, exact weighted triple counts and phase extraction on cycles.
The measurable factor, mixing and rate arguments are on paper.

[Countably many phases](PHASE_TOWER.md) extends the discrepancy argument to real rates and gives a binary stream carrying an infinite product of circle rotations.
