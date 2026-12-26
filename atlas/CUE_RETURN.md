# What lets a reversible controller reuse a prediction?

[Stop geometry](STOP_GEOMETRY.md) found that a useful advance bit separates
the two extremes from the middle three workloads. Here we ask what must
still be observable at completion to reuse that bit indefinitely.

## Access matters

A workload x supplies an advance cue c(x). The controller applies a
permutation selected by that cue. Its state must then display c(x).
After the workload it applies a permutation selected by a completion
report y(x). The next workload is arbitrary. No other input, retained
timing trace, external scratch space or reset is available. The cue
source itself is outside this model.

**A finite reversible controller works for every horizon exactly when
the report determines the cue.** This holds for any nonempty finite cue
alphabet. The report need only determine which cue was used. It can
forget everything else about the workload.

* If one report is compatible with k distinct cues, n rounds from one
  prepared state require at least kⁿ states. Restrict attention to one
  workload per cue with this same report. Undo the common finish operation,
  read the last cue and undo its write. Repeating recovers the whole word.
  With H distinguishable starts the lower bound is H kⁿ.
* If the report determines the cue, swap the blank symbol with the cue
  on arrival. Use the report to select the same swap at completion.
  All histories return to blank. The report is used as control and
  remains available to the environment.

This extends the [overwrite bound](OVERWRITE.md) to a returning signal.
It concerns logical state counts. The heat of generating a report or
storing it elsewhere is outside the model.

## Consequence for the five workloads

For lengths 1, 10, 20, 40, 400 the optimal one-bit timing cue is
{1,400} versus {10,20,40}. Its worst-case cost ratio is 800/401.

| Completion report | Reversible cue memory |
|---|---|
| Extreme or middle | Two states suffice forever |
| Any one short/long threshold | At least 2ⁿ states for n rounds |
| Small, middle, large with singleton extremes | Two states suffice forever |

Three ordered report levels are necessary and sufficient. Along the
ordered lengths, the cue changes twice. A monotone report has to separate
both boundaries. A report with the same two symbols as the cue can instead
be nonmonotone and suffice. The exponential lower bound is attained by
ignoring the threshold report and using the earlier overwrite register.

If an ordered binary completion report is the only option and the advance
cue may be redesigned, any indefinitely reusable binary cue must be a
function of that threshold. The best such timing ratio is 71/33, by the
threshold calculation in StopGeometry. This combination assumes the
timing policy only receives the displayed cue and no other hidden history.
Actual access to the completed length would change the report and remove
this obstruction.

[Lean](CueReturn.lean) proves the general criterion, cardinal lower bound,
and ordered report results. Run `atlas/check-cue-return.sh` and
`python3 atlas/test_cue_return.py`. The tests include Gemini-assisted
permutation, reversible register and irreversible overwrite controls.
