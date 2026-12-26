# A nonrepeating history with no detectable direction

Take the [four-branch reversible register](GAP_SHIFT.md). Choose its second coordinate uniformly on [0,32). The first coordinate can be arbitrary. The observer sees one binary flag per update. A gap is true, an ordinary write false.

The record almost surely never settles into repetition. Yet two different questions about time have exact and very limited answers.

* **What happens next?** After any finite history, the probability of a gap is 1/4. Always guessing an ordinary write achieves 75% accuracy. Any predictor restricted to the flag history does at best as well.
* **Which end came first?** Give an observer a fixed-length sample from the start, independently choosing with equal probability whether to reverse its presentation. Every classifier has exactly 50% accuracy. Knowing the complete dynamics does not help.

The observer in the second experiment gets no timestamps, state variables or indication of where a sample was cut. A stopping rule based on the observed data could itself introduce an asymmetry. For instance, stopping at the first gap puts a gap at one end.

## Proof

For any finite word, the starting interval length producing it is 32 times the product of the letter weights. Each inverse branch carries at most one quarter of the length of its target set. Summing the three ordinary branches gives the corresponding upper bound of three quarters. These upper bounds multiply from the front of a word. They must all be attained because appending the two possible final letters covers the parent event and their proposed weights add to one.

Consequently, adding a final symbol multiplies probability by its weight regardless of the prefix. Reversing the order leaves the product unchanged. Every word contributes equal probability to the two presentation hypotheses, so even a classifier customised to every word ties on average.

The uniform marginal matters. An absolutely continuous but biased initial law still gives almost-sure nonrepetition by [the earlier null-set proof](GapLaw.lean). It need not give the same forecasting or reversal probabilities. Uniform preparation restricted to the first gap band makes the first flag certain.

A sequence can supply infinitely many distinct histories without any statistical evidence for which way it runs. The argument assumes an ordered sequence of updates. It leaves open how a physical observer could establish that order or preserve an asymmetric record.

[Lean](GapPrediction.lean) checks the length bounds, exact extension law, reversal symmetry, measurability, connection to the machine, positive mass, forecasting bound and per-word classification identity. [Audit](check-gap-prediction.sh) · [Independent counts](test_gap_prediction.py) through length six.
