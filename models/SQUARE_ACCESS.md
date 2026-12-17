# When does a detectable phase correlation buy a win?

For the [real block model](SQUARE_CONJUGATE.md) with a known sign law, a fresh draw and classical feedback **within** each player's device, the following are equivalent.

* Some allowed measurement statistics distinguish the preparation from independent fair signs.
* Some nonempty visible sign product has nonzero mean.
* A strategy beats 8/9 in the uniform magic square.

The first two statements are equivalent by the [even component criterion](SQUARE_CONJUGATE.md). If every visible moment vanishes, every legal protocol matches the separable preparation, so the [classical ceiling](SquareLocal.lean) applies. The remaining direction requires turning a correlation into a choice between incompatible measurements. There is no communication between players.

## From an edge orientation to a strategy

Take a visible nonempty subset S and its moment c. Use the orientation to obtain real block products P for Alice and Q for Bob. On each selected pair use XY or YX, and use II elsewhere. Choose any j in S. Bob uses Zⱼ and Q for his first two columns in the [four-cell plan](REPLAN.md). The last column is constant. Pauli orthogonality in the conditional density expansion gives, for every Alice observable A on m qubits,

$$⟨A⊗(Zⱼ±Q)⟩=2^{-m}\operatorname{Tr}[A(Zⱼ±cP)].$$

Thus the best response against these columns is (7+√(1+c²))/9. Indeed P anticommutes with Zⱼ and both square to identity. The two trace expressions are each at most √(1+c²) for any contraction. The [row rounding argument](SQUARE_CONJUGATE.md#exact-best-response) handles all legal responses. Equality requires only the observables (Zⱼ±cP)/√(1+c²).

To implement these with separated blocks, write P = U⊗V with U on Alice's block containing j. Measure the factors of V separately and multiply the signs to get r. Then measure (Zⱼ±rcU)/√(1+c²) on the chosen block. Summing over the projectors (I+rV)/2 gives the required observable. Identity factors need no measurement. All these measurements are real. The same construction works for negative c.

If M is the largest absolute nonempty visible moment, or zero for an empty menu, the optimum **over this column family and all Alice replies**, including the classical fallback, is (7+√(1+M²))/9. The unrestricted threshold is exact. The unrestricted optimal score above threshold remains open.

## A price for local feedback

Now require Alice to choose all block measurements before seeing any of their outcomes. She may still combine outcomes arbitrarily afterwards. Hold Bob's columns fixed. If S lies inside one Alice block, the same optimum holds. **If S crosses Alice blocks, the simultaneous optimum is exactly 8/9** even at |c| = 1.

Condition on classical randomness. Let E be an effect on the chosen block and F an effect on all remaining blocks, allowing even a joint measurement there. Drop zero effects. Sample their outcomes independently with probabilities proportional to trace, as appropriate to Alice's maximally mixed state. Write z, u and v for the normalized traces of E against Zⱼ and U, and F against V, dividing by the trace of the corresponding effect. Each lies in [−1,1]. The mean of v is zero because V is a nonidentity Pauli string. Whatever output sign Alice assigns, the corresponding trace expression is bounded by the average of |z±cuv|. For each fixed E, convexity in v bounds this average by

$$(|z+cu|+|z-cu|)/2=\max(|z|,|cu|)≤1.$$

Both rows can attain one by measuring Zⱼ alone. This proves the ceiling. It does not exclude a better simultaneous strategy if Bob also changes the form of his columns.

For example choose four signs uniformly subject to product −1. Every proper subset has the independent fair law. Alice groups 12 and 34, Bob keeps all four separate. The full moment is visible via YYYY against XXXX. Using Z₁ and XXXX as Bob's columns, the value of a classical sign sent from Alice's second block to her first before its measurement is (√2−1)/9 of a unit win payment. The same sign available only for final processing is worth zero over the classical baseline. The physical state, blocks and Bob's plan stay fixed.

## Which layouts preserve every possibility of advantage?

Draw the graph on pair labels joining two labels if either player can measure them in the same block. Its induced components on S are the edge components of the earlier bipartite graph. A layout H preserves the existence of advantage from layout G for **every** sign law exactly when H contains all the edges of G. Adding edges only merges even components on a visible subset. Conversely, for any missing edge choose two equal fair signs on its endpoints and independent fair signs elsewhere. The only nonconstant moment is the missing pair, separating the layouts. Equal graphs therefore agree on the threshold and the optimized column-family value with feedback. They need not specify which player must wait for a result.

The [strategy compiler](square_access.py) orients a spanning forest and returns the two Pauli words. [Tests](test_square_access.py) check its output against Pauli enumeration, compare the two orders through four pairs, and check the conditional observable and simultaneous bound. The general proofs are written mathematics.

[Allow Bob to replan](SQUARE_BLOCKFLOW.md) with any X/Z pattern and Alice to use simultaneous real projective measurements within parity sectors. The whole family admits a classical simulation.
