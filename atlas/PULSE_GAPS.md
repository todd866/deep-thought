# A minimum clock for seeing the silences between registrations

The [peak detector](PEAK_MEMORY.md) registers a new high in a walk with unit steps and no consecutive retreats. Begin at a peak. What can an observer reconstruct from the pulses alone?

With a separate slot for every move, including silence, the pulse stream determines the walk. At a peak, silence indicates retreat. In a dip the next advance is forced. Without slots, each completed gap consists of d silent retreat-and-return pairs followed by one registering advance, so its duration is 2d+1 moves. If the observer sees only identical pulses, d disappears. An unfinished gap after the last pulse is excluded throughout.

## Exact size and forced periodicity

Suppose 0 ≤ d ≤ B independently in every gap. The auxiliary clock applies a fixed deterministic map f once per move, regardless of direction. We know its starting state and record its full state at each pulse. It may be irreversible. The smallest number of states permitting exact reconstruction of every finite sequence of completed gaps is **the least odd integer strictly greater than B**.

| Maximum silent pairs B | Possible gap lengths | Minimum states |
|---:|---|---:|
| 0 | 1 | 1 |
| 1 | 1, 3 | 3 |
| 2 | 1, 3, 5 | 3 |
| 3 | 1, 3, 5, 7 | 5 |
| 4 | 1, 3, 5, 7, 9 | 5 |

Moreover, every optimal clock traverses one cycle through all its states from launch. Even a design allowed to forget must be reversible at the optimum. This is a different route to rigidity than [Clock Starts](CLOCK_STARTS.md), where maximal start density forced periodicity in a display.

For example, a two-state toggle advances by the same amount over one and three moves. A three-state wheel separates them. In general, doubling is invertible modulo any odd m. With m > B a wheel identifies d by the change between its readings, including wraparound.

For necessity, every point along the orbit can be reached by immediate pulses. At each such point all B+1 odd-duration endpoints must differ. Any return in t ≤ B moves confuses a gap of one move with one of 2t+1 moves. If B is odd, a return in B+1 moves also confuses one move with B+2 moves. Thus the first repetition in a minimum machine must return to launch after visiting every state. For B=0 the one-state cycle suffices.

## Limits of the inference

* Even if total duration is supplied afterwards, an undersized clock fails on some two-gap record. Two distinct delays with the same first stamp can be exchanged. Both the total and the final stamp remain identical. One gap alone is determined by its total.
* Without a finite delay bound no finite auxiliary clock suffices. With a detector sensitive to direction, counting only retreats modulo B+1 always suffices, because the increment over one gap is d. The odd constraint belongs to the fixed, input-independent update.
* The pulse observer stores a sequence of stamps. The minimum counts auxiliary clock states, excluding the archive. An update per underlying move remains a premise. This does not derive an elementary time step or a universal preference for odd dimensions or primes.

## Verification

[Lean](PulseGaps.lean) proves the timed inverse, gap pattern, exact lower bound, wheel construction, two-gap collision, selective counter, unbounded obstruction and optimal period. The decomposition into gaps follows by repeatedly peeling off the forced retreat-return pair before a pulse. Gemini independently reviewed the parity argument and suggested the rigidity check. [Tests](test_pulse_gaps.py) enumerate every transition map up to six states for the lower bound, optimal maps through B=4, wheels through B=31 and legal timed histories through 18 moves. Run `atlas/check-pulse-gaps.sh` and `python3 -B atlas/test_pulse_gaps.py`.
