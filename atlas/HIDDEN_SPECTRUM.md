# Reading hidden state capacity from a collective correlation

Start with n ≥ 1 uniform bits, an independent binary record R with nonzero
bias B = Pr(R=1) − Pr(R=0), and an independent uniform auxiliary variable
with m ≥ 1 possible values. Apply any permutation and keep only the n bits.
For each visible word w define d(w) = 2ⁿ Pr(w) − 1.

[Lean](HiddenSpectrum.lean) proves that |d(w)| / |B| lies in the grid
0, 1/m, …, 1. Every grid point can be realised simultaneously at all
words by a self-inverse interaction with every proper marginal uniform.
Under that concealment condition [parity rigidity](ParityRigidity.lean)
makes the grid value exactly the absolute output parity bias divided by
|B|. Without concealment the bound is pointwise. Averaging arbitrary
words into a parity statistic need not preserve this grid.

## Counting and construction

Each word has 2m preimages. If c of them have incoming record 1, then
d(w) = (c−m)B/m. For sufficiency select k auxiliary values and exchange
the register with parity on those branches, leaving the others untouched.
The selector is conserved. This extends [the single extra bit](HIDDEN_TRANSFER.md).
The grid measures bias, not a linear fraction of entropy or heat.

## What a measurement can exclude

If the gain is a/b in lowest terms then b divides m. Conversely m=b
suffices for 0 ≤ a ≤ b. More generally, if b does not divide m, the
distance from a/b is at least 1/(bm). These implications are formalised
by denominator and resolution. For a certified gain within 0.001 of 1/3,
a uniform binary auxiliary memory with at most eight bits is impossible.
Nine bits suffice since 171/512 differs by 1/1536. Three equiprobable
states achieve the target exactly. Any experimental interval must account
for uncertainty in the input bias and in the concealment assumption.

The resource is the number of equally likely auxiliary states. This
does not measure spatial dimension or imply a particular oscillator
frequency. A selector with arbitrary weights can realise any gain in
[0,1] with just two states by weighting the active branch accordingly.
Even a deterministic gate can look stochastic after discarding its
selector. The construction alone provides no fresh randomness over time.

Run atlas/check-hidden-spectrum.sh and python3 -B -m unittest
atlas.test_hidden_spectrum. Tests exhaust the two-bit balanced count
patterns through m=5, check the forward permutations through n=5 and
m=12, and check the one-third gap through m=99.
