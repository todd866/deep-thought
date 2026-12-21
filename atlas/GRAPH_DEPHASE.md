# Which correlations survive when only differences fluctuate?

The [six-site filter](QUADRATIC_FILTER.md) used 63 chosen phase settings.
Here two time-independent statistical models approach that same filter
without a scheduled sequence. They give the same averaged state at every
uninterrupted duration for every initial state. A single intervening
reversal distinguishes them.

## Fixed couplings

Relabel the two complementary target words locally as all zero and all one.
In the six-site example these are the flagged words 99 and 141. On each
edge e = (i,j) use the diagonal operator H_e = n_i − n_j where n_i is
the bit occupation. Assign weight w_e ≥ 0. For a matrix element between
words x and y let d_i = x_i − y_i and m_e = d_i − d_j. Thus m_e is
one of −2, −1, 0, 1, 2. Define

    R(x,y) = Σ_e w_e |m_e|.

1. Frozen disorder. Draw independent centred Cauchy frequencies of scales
   w_e once per run. Use the fixed Hamiltonian Σ_e ω_e H_e. A zero weight
   means zero frequency. The characteristic function at m_e t is
   exp(−w_e |m_e t|). Each individual evolution is unitary.
2. Renewed kicks. On each edge an independent Poisson process of rate w_e
   applies exp(±iπ H_e/2) with independent fair signs. A single averaged
   kick multiplies the element by cos(π m_e/2). Summing the Poisson series
   gives exp(−w_e t (1−cos(π m_e/2))). For these five integer differences
   exactly, 1−cos(π m_e/2) = |m_e|.

Multiplication over independent edges therefore gives exp(−Rt) in both
models for t ≥ 0. This concerns ensemble averages at a single endpoint.
For background on static disorder and effective dephasing see
[Kropf, Gneiting and Buchleitner](https://arxiv.org/abs/1511.08764).
The Cauchy distribution has unbounded tails. Exact equivalence is an idealisation.

## Connectivity gives the rate

On a connected positive-weight graph R vanishes exactly when d is constant.
Zero means diagonal entries. The two other constants give the target
coherence and its conjugate. They survive exactly. All other coherences
decay. If the graph disconnects, distinct constants on its components give
extra survivors. No channel here generates an initially absent coherence.

For at least two sites let λ be the minimum weight of a nontrivial cut.
Every nonconstant d has a nonempty proper level set. Each edge leaving
that set contributes at least its weight to R. Conversely take x to be the
indicator of a minimum cut and y all zero. Then R = λ. This proves the
exact slowest unwanted decay rate even when λ = 0.

In the six-site X parity measurement only complementary words contribute.
There d takes values ±1, so R is exactly twice the weight of the cut
specified by x. The unwanted contribution to mean parity is at most
exp(−2λt). Indeed each off-diagonal magnitude is bounded by the arithmetic
mean of its two diagonal entries by positivity, and the ordered complement
sum of those bounds is one. The parity error bound is sharp for a balanced
superposition of a minimum-cut word and its complement. Other observables
can converge more slowly. Exact invisibility on proper subsets is generally
only a limiting property here.

For a unit-rate six-site path λ=1. A ring with the same total rate 5 has
six weights 5/6 and λ=5/3. To bound absolute parity contamination by 1%,
the path needs t ≥ ln(100)/2 ≈ 2.303 and the ring t ≥ 3 ln(100)/10 ≈ 1.382.
No loop-free graph with that rate budget can improve the worst-case bound.
The lightest singleton cut weighs at most the mean weighted degree 2×5/6.
This optimisation is a paper consequence of the proved gap.

## A direct memory test

Prepare a known off-target coherence with R>0. For example on the path use
the equal superposition of all zero and a word differing only at the first
site. Wait t, flip every bit, wait t, then undo the flip before reading.
The first flip negates every H_e in the toggling frame. Frozen frequencies
cancel exactly, restoring unit contrast. Independent kicks give contrast
exp(−2Rt), just as without a flip. For R=t=1 these predictions are 1
and about 0.1353. The protected pair itself cannot distinguish the mechanisms.
This is a spin echo in an ideal model. It checks persistence of the hidden
offsets. Both constructions allow reversible microscopic operations.

## What was supplied

The graph, common edge couplings, target-dependent sign convention and
initial state are supplied. A one-site phase kick of the same kind at rate
ε would damp the target by exp(−εt). This is conditional protection, not
self-repair. Time is a parameter of both models. They neither generate an
arrow nor derive the noise architecture from the thermal reservoirs.

[Lean](GraphDephase.lean) checks the rate formula's discrete cosine identity,
survivor classification, sharp cut comparison, parity bound and scalar echo
comparison. The probabilistic and quantum derivations and budget optimisation
are on paper. Run atlas/check-graph-dephase.sh and
python3 -B -m unittest atlas.test_graph_dephase.
