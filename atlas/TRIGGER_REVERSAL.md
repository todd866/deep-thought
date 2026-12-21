# A clock tick can give a recording a direction

Consider a reversible clock displaying 100100… with a uniformly random
phase. Its display histories and their reversals have identical laws.
Start a clip whenever the lamp is lit. At a lag of one or two steps the
lit end identifies the start perfectly. At lag three the clip is 1001
and the advantage vanishes. The clock has undergone no physical change.

## Exact classification limit

Use the [mirror model](MIRROR_PROGRAM.md) with a finite state space,
stationary mirror-symmetric weights μ and a display unchanged by the
mirror. Take a window W of n+1 consecutive samples. Accept it with
probability g(W). Once accepted, present it in either order with equal
probability. The observer knows the selection rule. Write rev for
reversing a clip and Z for the positive acceptance probability.

[Lean](TriggerReversal.lean) proves that an optimal rule calls the clip
forward when g(W) ≥ g(rev W). Its accuracy is

    E[max(g(W), g(rev W))] / (2 Z).

The expectation uses the original ensemble. Reversing that ensemble
preserves its law, so the two contributions to the score at each word
are weighted by its acceptance probabilities in the two orientations.
Their convex combination cannot beat the larger weight. This covers
randomised decisions using every sample. No independence of samples
or Markov property of the display is required.

For a yes/no trigger, accuracy simplifies to

    1/2 + 1/2 Pr[reverse fails trigger | forward passes trigger].

In particular, if recording starts on a tick, only the probability of
a tick at the other end matters. With a minimum tick separation of L,
every lag from 1 through L−1 gives perfect discrimination. For a regular
clock of period L, the accuracy returns to chance at every multiple of L.
Thus even a perfect direction signal can arise from the recording rule.

## A control for the research programme

Select fixed-length clips with a tick at **both** ends. This rule is
unchanged by reversal, so every classifier scores exactly half whenever
the selection has positive mass. Requiring no ticks in the interior
also preserves this symmetry. A surviving advantage would contradict
at least one assumption, including possible asymmetry of sampling,
measurement or preparation. It would not by itself identify dissipation.
A first hit after an external reset can bias phase weights differently
from sampling all eligible starts. That protocol needs its own analysis.

Run atlas/check-trigger-reversal.sh for the eight audited theorems and
python3 -B -m unittest atlas.test_trigger_reversal for finite checks.
