# The exact purity cost of one leaking triple

Let A,B,C,D be four visible qubits. The two states encoding a fair bit can be mixed. Divide the positive and negative parts of their difference by its nonzero trace distance to obtain orthogonal density matrices P and Q. The trace distance between their reductions on any group is that group's optimal guessing advantage divided by the full audience's advantage. Here advantage means twice the success probability minus one.

Assume every pair has zero advantage and each triple containing A retains the full advantage. Allow T=BCD any normalised advantage e from zero to one. Then

* P and Q are spin flips for every e.
* Each has largest eigenvalue at most $(1+e)/2$.
* **The maximum mean label purity is exactly $(1+e^2)/2$.**

Writing d for the physical full distance and J for half the squared Hilbert–Schmidt distance of the visible states, the result says $2J≤d^2+d_T^2$ where $d_T$ is the physical distance on T. For instance if $d=3/5$ and $J=9/40$, then $d_T≥3/10$. The triple missing A can guess with at least 65% success. The bound permits unobserved systems of any size.

## The missing cancellation

Use the [spin flip](SQUARE_SPIN.md) bar, which multiplies each Hermitian Pauli string by minus one per nonidentity site. As in the [zero-leak proof](SQUARE_RIGID.md), the winning triple differences consist of weight-three strings. Their positive and negative parts therefore exchange under the flip. Put

$$R=(P+\bar Q)/2,\quad Z=P-\bar Q,\quad Y=\bar Z^2.$$

R has maximally mixed singles. Its support and that of its flip are orthogonal globally and on the three winning triples. Z reduces to zero on those triples, so all strings in Z touch B,C,D. Its odd part acts trivially on A. Also $Z\bar Z=\bar Z Z=0$ by support orthogonality. Hence $Y+\bar Y=(Z-\bar Z)^2$ acts trivially on A. No even term of Y touches A.

Here we can remove the earlier requirement that T is private. Split Z into its odd part U and even part V. Every term of U is identity on A, and every term of V is traceless there. Thus

$$Y-\bar Y=(V-U)^2-(V+U)^2=-2(UV+VU)$$

has zero partial trace over A. **Y has no odd term supported on T alone**, even when R does.

As before, let $E_i$ replace site i by the maximally mixed state. The pairing of R with $(E_B+E_C+E_D-Id)(Y)$ is zero because Y is supported in the flip of R. Each string meeting k sites of T gets multiplier $2-k$. Singles vanish against R. All other nonidentity strings either have k equal to two, are even and touch A, or are odd and supported only on T. Only the identity remains and its contribution is $Tr(Y)/8$. Positivity gives $Y=0$, so $P=\bar Q$.

## The spectral bound and equality

Take a unit eigenvector p of P of maximum eigenvalue λ. The [fourth-triple identity](SQUARE_SPIN.md) uses only perfect discrimination on the three winning triples and pair privacy. It says that the T reductions of p and its spin flip have orthogonal supports. Measuring the support of the first reduction accepts P with probability at least λ and Q with probability at most $1-λ$. Hence $e≥2λ-1$. For $λ≥1/2$ the purity is at most $λ^2+(1-λ)^2≤(1+e^2)/2$. For smaller λ it is at most λ. The other label has the same spectrum.

The [biased parity construction](SQUARE_STABILITY.md) has eigenvalues $(1±e)/2$ in each sign space, keeps all pairs private and gives T exactly e. To realise any desired full distance d, take the visible states to be the two mixtures of P,Q with weights $(1±d)/2$ in opposite orders. Their difference is $d(P-Q)$.

At equality with $0≤e<1$ each label has exactly two nonzero eigenvalues. In the support measurement above, both probability bounds must be tight. In particular the smaller component of Q lies entirely in the measured support on T, and the smaller component of P lies in the flipped support by symmetry (at e zero use the complementary member of the chosen eigenbasis). This identifies a necessary feature of optimisers without claiming a unique encoding.

[Exact checks](test_square_leak.py) enumerate the Pauli anticommutators and the surviving support classes, verify the spectral inequality on rational spectra and check the physical example. The [biased code tests](test_square_stability.py) trace all visible groups. The proof requires exact pair privacy and exact preservation of advantage on the designated triples. See the [stability estimate](SQUARE_STABILITY.md) for errors there.

[Two variable triples](SQUARE_TWINS.md) can retain independent fractions of the full advantage with mixed labels. Pure labels force equal fractions.
