# How often must a reversible observer forget?

At A, the [mirror clock](TICK_MIRROR.md) can go to B or C. Seeing the
previous letter distinguishes ABC from ACB. Who supplies that memory?
A reader that arrives blank and learns by watching has a different task
from a reader already carrying the correct previous letter.

## Exact state cost

Consider r ≥ 1 possible repeating runs. Each returns to the same marker.
Its next label is fixed for that run and distinct across runs. At each
visit the observer predicts that label from its finite register. Every
run starts with the same blank register. The intervening observations
can update the register by any permutation depending on the run. For
example, reversible updates controlled by successive readings compose
to one such permutation on each repeated lap. No external lap count
or fresh memory is available. Score only predictions at the marker.

For k ≥ 0, to make at most one error per k+1 predictions on average
**on each run**, the smallest possible number of register states is

    1 + (r − 1) k.

| Possible next labels | At most 10% errors | At most 1% errors |
|---|---:|---:|
| 2 | 10 | 100 |
| 3 | 19 | 199 |
| 8 | 64 | 694 |

These are configurations. A hundred configurations fit in seven bits.

## Why the errors come back

A finite permutation takes the blank around a cycle from the first
lap. Every visited register state occurs once per cycle. Counting the
fraction of incorrect states therefore gives the long-run error even
after discarding any finite training period. In fact a register of
size m returns to blank within every m consecutive predictions.

At blank the predictor favours one label. Each other run incurs at least
one mistake per cycle and needs at least k correct states. Those states
are disjoint across labels because each has a single prediction. None
is blank. This proves the lower bound.

For attainment leave blank fixed on the favoured run. For each other
run cycle through blank and k private states predicting that label.
Fix all remaining states. The revealed next label can control that
permutation after the prediction. The favoured run has zero errors.
Every other run makes exactly one error every k+1 visits.

## What this says about learning

The ability to store a distinction and the ability to acquire it from
a common blank and keep it forever are different. A reader supplied
with the label can preserve it by doing nothing. A many-to-one update
that overwrites the register with the observed label learns in one lap.
That overwrite fails injectivity on the register. A larger reversible
device could retain the displaced state elsewhere. Such an account
must include that extra memory or explain why the repeated input
assumption fails. The result imposes no heat cost and says nothing
about a growing environment or a changing input sequence.

[Lean](BlankOrbit.lean) proves recurrence, the sliding-window bound,
the orbit-count lower bound and a permutation construction attaining it.
The reduction to one permutation per run assumes repeated inputs and
no feedback to the source. The theorem uses no distribution over runs.
Run atlas/check-blank-orbit.sh and python3 -B -m unittest
atlas.test_blank_orbit. The tests optimise all guess tables and lap
permutations through five states and four labels, and check recurrence
through six states.
