# Exact reset reliability at fixed bath energy range

Use the [hidden-age reset model](SYNC_BATH.md). At a known clock phase,
K ≥ 2 equally likely report ages give K distinct memory states. The bath
starts independently in a finite Gibbs distribution g. A trial succeeds
if a joint permutation leaves the reader in a single prescribed blank
state and the bath energy rises by at most k_B T ln K. Optimise over
permutations and all finite baths with energy range at most D ≥ 0
in units of k_B T.

Write exp(D) = K^d r with integer d ≥ 0 and 1 ≤ r ≤ K. The minimum failure
probability is exactly

    ε = 1 / (1 + d + r/(K−1)).

The two representations at a shared endpoint give the same answer.
For two ages and integers j ≥ 0 the optimum at D = j ln 2 is 1/(j+2). Thus 99% success
first becomes possible at D = 98 ln 2, about 67.93. This is the energy
span of the bath. The permitted rise on a successful trial is only ln 2.
The distinction matters because neither quantity measures mean work.

## Lower bound for every finite bath

Let A bound the largest atom and suppose A ≤ K^d r g(b) for every b.
The Gibbs translation is immediate from g(b) proportional to exp(−E(b)).
The input and output bath weights x,y of a successful trial obey x ≤ Ky.
Different successful inputs need different destinations by reversibility.

Assign a nonnegative value V to each destination weight using

    V₀(x) = A/(K−1)
    Vⱼ₊₁(x) = (min(A,Kx) + Vⱼ(Kx))/K.

These functions increase weakly with x and decrease weakly with j. Thus
x + V_d(x) ≤ K V_d(y) on every success. Induction gives
V_j(z) ≤ (j + r/(K−1)) z whenever A ≤ K^j r z for z ≥ 0. The induction
step uses Kz, which need not be an atom. At j = d put c = d + r/(K−1).
Sum the edge inequality over successes. Add the nonnegative slack
c x − V_d(x) over successes to the left and over all inputs to the right. Each destination is charged at most once, and
each atom occurs in K inputs. Cancelling the V terms yields
(1+c) K (1−ε) ≤ Kc.

## A finite bath attaining equality

Number K^(d+1) bath states from zero. Give node zero the weight r
(that is, its unnormalised probability is r). For each j from 0 to d,
give nodes K^j through K^(j+1)−1 unnormalised probability K^(−j).
The total is r+(d+1)(K−1). The largest to smallest ratio is K^d r.

For each blank destination b, choose input age b mod K and source
node floor(b/K). In particular one age stays at the root. The other
K−1 root branches enter the first layer. Later layers branch K ways.
Every chosen pair respects the energy cap. Every omitted input lies
in the last layer. The matching extends to a permutation of the full
reader and bath, and the last layer carries exactly the failure mass.

The number of bath states in this construction can be enormous. For the
99% example, d = 97 and r = 2 give 2^98 states. Minimal bath size is
a separate question. No local interaction, energy-conserving dynamics,
work supply or repeatable bath preparation is derived.

[BathOptimum.lean](BathOptimum.lean) verifies the general inequality.
[BathTree.lean](BathTree.lean) verifies normalisation, the spectrum
bounds, the reset matching, the per-success constraint and equality.
Both proofs use probability ratios so they apply without evaluating
transcendental functions. The conversion to physical units uses the
assumed Gibbs law.

Run atlas/check-bath-optimum.sh, atlas/check-bath-tree.sh and
python3 -B atlas/test_bath_optimum.py. Exact rational tests cover 60
construction cases and exhaustive assignments on four-state baths.
