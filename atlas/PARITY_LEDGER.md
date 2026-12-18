# When a final bit helps only with forgetting

A third state can save half a bit of local information loss even when
every proper subset of the input bits is independent. The last bit never
changes the correct answer. It helps recover the state being discarded.

## Model

Use the [local ledger](RESET_LEDGER.md). A deterministic machine starts
blank and decides correctly on every word, including zero-probability words.
The only memory is its state. Charge H(old | new, current bit) per update
and H(final) for a reset without side information. All units are bits.
This excludes preparation of the input and makes no claim about heat.

For n ≥ 3 take n−2 fair independent bits with parity P, an independent fair
bit Y and a final bit Z = P XOR Y XOR E, with independent Bernoulli noise
E of rate e in [0, 1/2]. Every word has weight 2^(1−n) times either 1−e
(even parity) or e (odd). Summing over any one coordinate gives the same
mass 2^(1−n) for every remaining word. The decision D = P AND Y is fixed
before Z arrives.

## Sharp bound

Write h for binary entropy and Q = P XOR Y. The minimum total charge is

    h(1/4) + min(1/2, G(e))
    G(e) = H(Q | D,Z) = (3/4)[h(2/3) + h(e) − h((2−e)/3)].

Indeed D = 1 fixes Q, while given D = 0 the probability of Q = 1 is 2/3.
The two strategies tie at e ≈ 0.1985606731. This crossing is unique since
h((2−e)/3) = h((1+e)/3) and h′ is positive and decreasing below 1/2,
with e ≤ (1+e)/3. G rises from zero to about 0.689.

Both strategies accumulate P by reversible XOR updates. Two states suffice
to store D immediately, losing one bit exactly when Y = 0. Alternatively
store (D,Q), which has three values. Given Y this recovers P. On reading
Z, keep just D at cost G(e). At zero noise the discarded state is recoverable
on the support, although the update merges states on unrestricted words.

## Why arbitrary extra memory cannot improve this

Let R, S, T be states just before Y, after Y and after Z. R determines P
by testing continuation Y = 1, Z = 0. Both S and T determine D because
all completions must be handled. The Y charge is at least H(P | S,Y).
Determinism and data processing give

    H(S | T,Z) + H(T) = H(S | Z) + I(T;Z)
                      ≥ H(D) + H(S | D,Z).

Condition both remaining conditional entropies on the first n−3 bits U.
This can only decrease them. U is independent of (P,Y,E) since one fair
prefix bit remains. For fixed U, S is a function of (P,Y).

* If 00 and 10 have the same state, H(P | S,Y,U=u) = 1/2.
* Otherwise the three equiprobable D = 0 inputs split into at least two
  classes. Their entropy is at least h(2/3), attained by a 2+1 split.
  Thus H(S | D,U=u) ≥ H(Q | D). Also I(S;Z | D,U=u) ≤ I(Q;Z | D)
  because Z depends on the inputs only through Q and fresh noise.
  Subtracting gives a charge at least G(e).

Average the smaller bound over U. With only two states the first case is
forced since 11 needs a separate state. This proves optimality for all n.

[Lean](ReversibleRead.lean) covers recovery and the three distinct states.
The entropy argument is analytic. [Tests](test_parity_ledger.py) check all
27 label assignments for the three rejecting inputs, n from 3 through 8,
and selected noise levels. They do not enumerate arbitrary machines.

[Learning the noise rate](PARITY_LEARNING.md) prices a persistent counter across independent blocks.

[Oscillator realisations](PHASE_PARITY.md) separate a single phase relation from a smooth product interaction.
