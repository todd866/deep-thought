# When a longer clock loses a coordinate

Take the [three-channel record](DRIFTING_RECORD.md) of four fixed amplitudes. At phase a it reads (x, y, z cos a + w sin a). Let the hidden pair advance by π/3^q per tick, for a nonnegative integer q. Read at launch and once per return of a [k-cell ternary clock](TRIT_RELAY.md), k ≥ 1.

**The full history identifies the four amplitudes exactly iff k < q.** Below that cutoff the first two readings already suffice. At or above it every sample lands on a multiple of π, so any two states differing only in w have identical histories. For q = 4 a three-cell clock samples every 27 ticks, giving a phase difference π/3. A fourth cell extends the interval to 81 ticks and makes w invisible forever.

The loss comes from discarding intermediate readings. Keeping the three-cell readout alongside the fourth preserves recovery. This is sampling aliasing with a calibrated drift and ideal precision. Small detuning can restore exact injectivity while leaving the inverse poorly conditioned. The integer base three comes from the clock alphabet. This gives no particle dimension or privileged number of spatial dimensions.

A [second internal mark](MIDPOINT_CLOCK.md) restores visibility for every nontrivial divisor of this odd clock period and maximises the two-reading determinant for each.

## Why the relay scales

This is a case of Shiraishi and Takesue, [Complete Ergodicity in One-Dimensional Reversible Cellular Automata](https://link.springer.com/article/10.1007/s10955-025-03529-3), Type 1. We use the orientation with permutations (20), (20), (120) for inputs 0, 1, 2. The clock construction is prior work.

Start with the first trit's cyclic word 201. In general choose an origin so the last cell emits W = w followed by 1. The prefix w consists of pairs 11 and 20 with an odd number of 20 pairs. Each 11 acts trivially on the downstream trit. Each 20 swaps 0 and 1. The final 1 swaps 0 and 2. Thus one pass sends 1 → 2 → 0 → 1 across successive returns.

Over three passes from 1, record the downstream state immediately after each tick. This shifts the next origin by one tick. The output again ends in 1. Its preceding pairs consist of the outputs on w from 1, then a 2 followed by the outputs on w from 2 and a 0, then the outputs on w from 0. The middle part pairs as repeated 20. Each input position sends the three initial values to three distinct values, so the prefix has exactly |w| + 1 twos, an odd number.

Consequently the whole chain cycles through every configuration. Inductively the upstream prefix returns only after multiples of its period. At each such return the last cell advances around a three-cycle. The first joint return therefore triples the period, exhausting all 3^k states. Changing the origin leaves that orbit intact.

## Verification boundary

Run `atlas/check-trit-induction.sh`. [Lean](TritInduction.lean) checks the word invariant, length, return permutation, post-update recurrence and the exact history criterion for those lengths. The later [stream proof](RELAY_STREAM.md) verifies the arbitrary-depth period and first hit directly from the local dynamics. The five-cell tuple check is separate.

Run `python3 -B atlas/test_trit_relay.py` for the simulator checks, including 108 clock-depth and drift combinations using exact half-turn remainders.
