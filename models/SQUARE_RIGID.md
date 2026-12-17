# The four-qubit veto forces spin reversal

The exact four-qubit problem has a sharp answer. **The largest possible mean purity of the normalised labels is 1/2.** In fact each label has largest eigenvalue at most 1/2. The [two sign spaces](SQUARE_HIDDEN.md) attain the bound. This closes the gap in the [component calculation](SQUARE_SPIN.md) without assuming the form of the encoding.

Let P,Q be the positive and negative parts of the visible branch difference divided by its nonzero trace distance D. They are orthogonal density matrices. Use four qubits A,B,C,D, writing T for BCD. The labels agree on T and every pair. On each triple containing A they have orthogonal supports. Equivalently those triples retain the entire visible trace distance, even when the physical branches are mixed. The purity ratio $J_{ABCD}/D^2$ is the average of the two label purities. Here D in a formula denotes distance, while D in a group name denotes the fourth reader.

## Why a difference cannot hide on the fourth triple

Write $\bar X$ for conjugation by the spin flip. This real-linear operation preserves products and reduction to subsystems. On Hermitian matrices it changes a Pauli coefficient of total weight w by $(-1)^w$. As in the [component proof](SQUARE_SPIN.md), each winning triple has only weight-three terms in its label difference. The spin flip exchanges its positive and negative parts. Thus P and $\bar Q$ have identical winning reductions, and all singles are maximally mixed.

Set $R=(P+\bar Q)/2$ and $Z=P-\bar Q$. The reductions of R and $\bar R$ have disjoint supports on every winning triple. The reduction of R on T is spin invariant because $P_T=Q_T$. Also Z vanishes on every winning triple, so each of its Pauli terms touches all three sites of T. The odd part of Z therefore acts trivially on A:

$$Z-\bar Z=I_A⊗K.$$

The support of Z lies inside that of R. Similarly $\bar Z$ is supported inside $\bar R$, so their product vanishes in both orders. Squaring the last display and setting $Y=\bar Z^2$ gives

$$Y+\bar Y=I_A⊗K^2.$$

In particular **every even-weight Pauli coefficient of Y involving A vanishes**. Also Y is positive and supported in $\bar R$.

Let $E_i$ replace qubit i by the maximally mixed state, leaving the partial trace on the other sites. Since Y and R have orthogonal supports both globally and after tracing out any single site in T, we have
$$Tr\big[R(E_B+E_C+E_D-\mathrm{Id})(Y)\big]=0.$$
Indeed $Tr(R E_i(Y))$ is half the overlap on the remaining triple. The support inclusion survives partial trace by positivity and finite dimensionality.

On a Pauli string touching k sites of T the map in parentheses multiplies by $2-k$. Only the identity contributes to this trace.

| k | Reason the nonidentity terms vanish |
|---|---|
| 0 | R has zero single-site expectations on A. |
| 1 | A single-site expectation vanishes in R. A two-site term involving A vanishes in Y. |
| 2 | The multiplier is zero. |
| 3 | The T-only term is odd on the spin-invariant reduction of R. The four-site term vanishes in Y. |

The identity contributes $2Tr(Y)/16$. Hence $Tr(Y)=0$, forcing $Y=0$ and $Z=0$. We conclude $P=\bar Q$ and the common T reduction equals its own spin flip.

## From symmetry to the optimum

Take a unit eigenvector p of either label with eigenvalue λ. Its T reduction is orthogonal to its spin flip by the [fourth-triple identity](SQUARE_SPIN.md). The common T state places mass at least λ on the support of this reduction. Spin invariance assigns the same mass to the orthogonal flipped support. Hence $2λ≤1$. Each label purity is at most 1/2, with equality only for two equal nonzero eigenvalues. The example attains both simultaneously.

At visible distance $3/5$ the half squared Hilbert–Schmidt distance is therefore at most $9/50$ for any exact four-qubit veto. This excludes the [pure ternary example's](SQUARE_VETO.md) value $9/25$ even if hidden systems of unrestricted size are allowed behind the four visible qubits. It does not identify the hidden system. For noisy access use the [mixed bound](SQUARE_HIDDEN.md). The exact proof uses orthogonality.

[Checks](test_square_rigid.py) enumerate all Pauli terms and verify the cancellation independently on an integer matrix basis. The global proof is mathematical, with no claim of an experimental observation.

[Stability under imperfect access](SQUARE_STABILITY.md) gives an explicit upper bound converging to one half and an example violating the exact ceiling at every positive leakage.

[The one-leak theorem](SQUARE_LEAK.md) removes the privacy condition on BCD entirely for spin reversal and gives the exact purity curve.

[Lean](SquareRigid.lean) checks cancellation of the grouped Pauli pairings, the disjoint mass bound and the purity inequality for spectra in common integer units. The support reductions and identification of the pairings are written arguments.
