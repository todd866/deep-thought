# Resetting a clock reader when its age is hidden

Consider the [reversible observer](SYNC_COUNTER.md) at a known clock
phase. Choose the report age uniformly among K possibilities independently
of a finite Gibbs bath. Every exact reader distinguishes those ages
internally. A reset permutation on reader and bath must return the reader
to a specific blank state. It may use the phase, but has no other source
of storage or side information about age. This preparation is a modelling
choice. At a scheduled reset the age might already be known.

## A finite energy range limits reliability

Use dimensionless energies E in units of k_B T, shifted to lie in [0,D].
Write g(b) = exp(−E(b))/Z. Count a trial as successful only if the reader
is blank and bath energy rose by at most ln K. Let ε be the probability
of failing either test. For K > 1, [Lean](SyncBath.lean) gives

    ε ≥ ln K / (1 + D + ln K).

Thus 99% success for two equally likely ages requires D ≥ 99 ln 2 − 1,
about 67.62. There is no bath state count in this inequality. Adding
degeneracy within a fixed energy range cannot evade it. The constraint
is on each counted trial. A bound on the average energy rise is different.

## Why it works

The reset is injective, so distinct successful inputs need distinct
outgoing bath states. Give each destination y the weight g(y)(1+E(y)).
For a successful pair b → y let d = E(b)+ln K−E(y) ≥ 0. Then

    K g(y)(1+E(y)) = g(b) exp(d)(1+E(y))
                    ≥ g(b)(1+E(b)+ln K).

Sum over successes. The destination weights are used at most once.
Adding the nonnegative slack g(b)(D−E(b)) on the input side, bounded
above by its sum over all inputs, gives the result after dividing by K.

Two other checks follow from the same injection. With any dimensionless
cap q, success probability is at most exp(q)/K. With B bath states and
minimum Gibbs probability m, even with no cap the failure probability
is at least (K−1)Bm/K. The Lean quantity mass sums bath weights before
division by K. The floor bound is sharp whenever B selected inputs can
be matched to the B destinations and all omitted inputs have weight m.
The proof extends this matching to a permutation on the full joint space.

## A family approaching the range bound

For integer depth d use a K-ary tree with Kʲ states of energy j ln K at
level j from 0 to d. The Gibbs law gives each level mass 1/(d+1). Send
each internal node and age to the corresponding child with the reader
blank. Send one leaf and age to the root with the reader blank. These
assignments exhaust all blank destinations. The remaining inputs are
all at the minimum Gibbs weight. This attains the floor bound with every
successful rise at most ln K. Its failure probability is exactly

    (1 − K^(-(d+1))) / (d+1).

The range bound is 1/(d+1+1/ln K), so their ratio tends to one at
fixed K as d grows. For K = 2 and d = 99 this gives 99% success within
an energy range one k_B T above the necessary lower bound. The example
uses 2^100−1 bath states. It is a mathematical construction.

The general inequalities and abstract matching theorem are Lean checked.
The tree calculation and asymptotics are paper consequences. The model
allows arbitrary permutations, does not impose energy conservation on
the interaction and supplies no work source. It does not assert a heat
cost per tick or an unconditional thermodynamic price for time.

Run atlas/check-sync-bath.sh and python3 -B atlas/test_sync_bath.py.

Six tests include exact tree weights, small optimal assignments and all 1,680 assignments per spectrum for 56 four-state baths with two ages.

[Exact reliability](BATH_OPTIMUM.md) sharpens the energy-range bound and supplies a finite attaining bath for every range.
