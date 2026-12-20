# When changing the observed questions cannot recover a majority

In the [previous example](ECONOMICAL_EDGE.md) dropping one particular
question restored strict channel majorities. With one more channel, a
single system defeats **every** choice of m questions out of m + 1, for
every m ≥ 3. This settles the equality case of the [majority guarantee](DOMINANT_CHANNELS.md)
when the observer may select the questions after inspecting the weights.

The model has one direct direction, margin 1/2, direct scores 1/2 and
squared corrections 0 or 1. Two questions are special. Each of the m − 1
ordinary questions has its own unit channel. Three shared channels cover
the first special question, the second, or both. Each has weight m − 1
on the questions it covers and 1 everywhere else.

If either special question needs correction, activate the channel covering
exactly the ones that need it at level 1/m. Otherwise leave all three off.
Ordinary channels always supply their own binary targets. This gives error
at most 1/m on every entry. Predictions can reach 1 + 1/m. The exact
underlying corrections still satisfy the cap.

Any m questions include at least one special question. On a shared channel
its weight is at most m − 1, while the other m − 1 weights total at least
m − 1. On a unit channel its weight is zero. It can never have a strict
majority. This concerns how weights are distributed. The predicted answers
remain recoverable by thresholding at 1/2.

For m = 499, the construction uses 500 questions and 501 channels.
The [matching lower bound](ADAPTIVE_MAJORITY.md) proves that 501 is the
minimum for simultaneous failure in the full binary cube model.

[Lean proof](TwinEdge.lean) · [Exact checks](test_twin_edge.py) for all
1,008 binary patterns across m = 3 through 8 and every single omission.
Run `sh atlas/check-twin-edge.sh` and `sh atlas/check-tests.sh -p test_twin_edge.py`.
