# Can a permanent memory tell which way a film runs?

Take the [tree reader](KNOT_WINDOW.md) with a minimum gap of four steps
between errors. Give an observer a film of a single light, played forward
or backward with equal odds. Two possible lights are on equally often.
One leaves the observer at chance forever. The other allows 60% correct
guesses with just four frames.

## Two ways of watching the same motion

Condition on the original bit being one. In the active phase coordinates
of [the schedule](KnotSchedule.lean), write 4 for the waiting state.
For the stationary experiment start uniformly over the five phases,
independently of future inputs. Each fair bit picks one permutation.

| Current phase | 0 | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|---:|
| Next phase on input 0 | 1 | 2 | 3 | 0 | 4 |
| Next phase on input 1 | 1 | 2 | 3 | 4 | 0 |

Both permutations preserve the uniform distribution. The phase process
has a direction. Phase 0 always goes to 1, and 1 never goes to 0.
The original reader makes an error only in phase 0. Its three-reading
majority still recovers the bit.

* Light A marks phases 0 and 1. Phase 1 occurs exactly one step after
  phase 0. So A is the OR of two consecutive phase-zero indicators.
  OR on adjacent pairs commutes with reversing a film. Stationarity
  lets us start the pairs one frame earlier, so the theorem below
  gives reversal symmetry at every length.
* Light B marks phases 1 and 4. The film 0010 occurs in 6 of 40 equally
  likely trials, its reverse 0100 in 8. Another pair, 1010 and 0101,
  occurs 4 and 2 times. Both lights are on 40% of the time.

For clarity, the four-frame figure comes from enumerating five starts
and eight input strings. If C counts films, the best score is
`sum_w max(C(w), C(reverse w)) / 80` over all 16 words, including those
absent in the forward sample. This gives 40/80 for A and 48/80 for B.
The two lights are alternative observations of the phase, separate
from the original memory decoder. Equal firing rates only match the
one-frame distributions.

## A general limit for one marked state

For any stationary finite Markov chain, report one exactly when the
chain visits a particular state. **Every finite report has the same
probability as its reverse.** Detailed balance of the chain is unnecessary.

Between two visits the chain starts afresh at the same state. The
probability of a film with visits at both ends factors into first-return
probabilities. Reversal changes only the order of those factors.
Summing over a missing end frame and using stationarity gives the result
for all other films by induction. This is a renewal argument.

## Where the fair inputs come from

Prepare the reversible four-regular tree with matched fields and root bit
one. Fix all sites except one at each positive distance from the root.
The first n unfixed bits map bijectively to the next n root readings.
Each new shell contributes a fresh parity bit. Thus independent fair
shell bits give independent fair inputs even on an arbitrary fixed
background. Randomness enters with the preparation.

Now start the reader at its designated blank, a pulse at step zero.
For a legal pulse pattern spanning n steps with k further pulses and
final age a since the last pulse, the exact number of input words is

```
2 ^ (k (H − 1) + min(H − 1, a)).
```

The first H − 1 inputs after a pulse are unrestricted. At every later
step, exactly one value produces the requested outcome. Dividing by
2^n gives independent complete gaps of length d ≥ H with probability
2^−(d−H+1). The mean gap is H + 1.

When a film starts and ends in a pulse, its interior carries no clue
about direction. When just one end has a pulse, that end is the start.
With equal playback odds the best success rate is 1 − p(n)/2, where
p(n) is the probability of a return at step n. Here p(0) = 1,
p(1) through p(H − 1) vanish, and for n ≥ H the geometric waiting
law gives p(n) = (p(n − H) + p(n − 1))/2. At H = 10 this gives
100%, 75% and 87.5% after 9, 10 and 11 steps respectively.

The prepared start supplies a reference point. The stationary experiment
removes it. Both compare playback directions of recorded samples. Neither
establishes thermodynamic dissipation or an origin for cosmological time.

## Checks and scope

- [KnotArrow.lean](KnotArrow.lean) proves the shell bijection, exact
  input counts and reversal for pulse endpoints. Run
  `atlas/check-knot-arrow.sh`.
- [PulseReversal.lean](PulseReversal.lean) proves the general stationary
  theorem, optimal prepared-start test and score identity, and verifies
  the five-state permutations, firing counts, OR identity and four
  selected film counts. Run `atlas/check-pulse-reversal.sh`.
- [Exhaustive checks](test_knot_arrow.py) exercise the original reader,
  tree, return law and guessing rule. The OR argument, probability
  normalisations and full four-frame score above are deductions from the
  counts. No priority claim is made.
