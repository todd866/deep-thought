# Losing a majority at minimum channel count

The [majority guarantee](DOMINANT_CHANNELS.md) breaks at the same
error on a **fixed** block even when there are no spare channels.
The distinction between choosing the block before and after inspecting
the weights matters.

Take m ≥ 3 and n = m + 1 questions. Use one direct direction, constant
direct score 1/2, margin 1/2 and squared corrections of zero or one.
Every binary pattern occurs. Pick any m questions S and any p in S.

* Give p's channel weight m − 1 on p and weight 1 on every other question.
* Activate that channel at 1/m when p needs correction and zero otherwise.
* Give every other question a unit channel carrying its exact target.

When p needs correction, its prediction is low by 1/m and each other
prediction is high by 1/m. Otherwise every prediction is exact. The
cap applies to the underlying corrections. Predictions may exceed it.
The known [approximate lower bound](CorrectionFeatures.lean) forces
at least n channels because 1/m is below the margin. This uses exactly n.

Within S the special channel splits its weight equally between p and
everyone else combined. No other channel serves p. Yet on the m questions
obtained by dropping p, every remaining question has a channel entirely
to itself. The system and its error budget have stayed fixed.

For m = 499 this example uses 500 questions in one direct direction.
It does not establish failure for every choice of 499 questions in one
system, or for the earlier 1,000-question geometry.

[Lean proof](EconomicalEdge.lean) · Run `sh atlas/check-economical-edge.sh`.

[Exact rational checks](test_economical_edge.py) exhaust all patterns for
m = 3 through 8. They also test a variant with predictions bounded by one.
Give the outside row zero shared weight and reduce each individual activation
by the shared contribution, stopping at zero. This keeps the outside row
exact and the same worst error on S. This variant is separate from the Lean proof.

[One extra channel](TWIN_EDGE.md) permits simultaneous failure on every block of the same size.
