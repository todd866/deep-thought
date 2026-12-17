# All group scores and purity can miss a parity record

In the [two-triple experiment](SQUARE_TWINS.md), can the optimal guessing scores of **all** groups and both label purities determine whether some choice of local axes gives an already dephased AB parity? No. Two four-qubit examples agree on these data. The smallest purity loss on dephasing a local parity is respectively 1/100 and zero. The first example even retains all its group scores under the minimising intervention.

## Matched preparations

Order AB strings as 00, 11, 10, 01. For label s equal to 0 or 1 attach two identical bits CD to each AB string, each equal to $a⊕b⊕s$. In this four-dimensional subspace use the density matrix

$$\frac1{40}\begin{pmatrix}
10&a_0&σ x&σ y\\
a_0&10&σ y&σ z\\
σ x&σ y&10&a_1\\
σ y&σ z&a_1&10
\end{pmatrix},\qquad σ=(-1)^s.$$

| Preparation | $a_0$ | $a_1$ | x | y | z |
|---|---:|---:|---:|---:|---:|
| I | 2 | 2 | 4 | 1 | 0 |
| II | 4 | 0 | 2 | 1 | 2 |
| I after XX dephasing | 2 | 2 | 2 | 1 | 2 |

All four-by-four matrices have unit trace and are positive by strict diagonal dominance. The labels have disjoint supports. Either ABC or ABD can compute the label. Every pair has identical reductions. On ACD the difference has two off-diagonal two-by-two blocks with entries $(x+z)/40$ after ordering by complementary bit strings. On BCD the entries are $2y/40$. The trace distances are 1/5 and 1/10 respectively. At equal prior the corresponding optimal accuracies are 60% and 55%.

For I and II each purity is $452/1600=113/400$. Conjugating by XX reverses both AB bits while keeping CD unchanged, swapping x and z. Averaging with this conjugate therefore leaves II fixed and sends I to the last row with purity $436/1600$. All scores are unchanged. A change in purity can be detected by a two-copy swap expectation, assuming repeated independent preparations of the same label.

## Optimising over the continuum of bases

A local parity is $H=(u·σ)⊗(v·σ)$ on AB for unit real three-vectors u,v, with σ here denoting the Pauli vector. The operation $ρ↦(ρ+HρH)/2$ decreases purity by $\|[H,ρ]\|_2^2/4$ in Hilbert–Schmidt norm. Write $w_{ij}=u_i v_j$. These nine coefficients have squared sum one and satisfy $w_{YY}w_{ZZ}=w_{YZ}w_{ZY}$.

For either label of I form the real Gram matrix of the commutators of the nine Pauli products with $40ρ$, in lexicographic XYZ order. The [integer matrix calculation](test_square_basis.py) gives diagonal

    64 144 904 128 80 904 904 904 144

and only two nonzero off-diagonal pairs, YY with ZZ at −64 and YZ with ZY at 352. By the product identity above their combined contribution to the quadratic form is $576 w_{YZ}w_{ZY}$. This is at least $-288(w_{YZ}^2+w_{ZY}^2)$. Every remaining diagonal coefficient is at least 64, with equality only at XX. Hence the minimum loss is $64/(4·40^2)=1/100$, attained only at XX up to sign.

The conclusion concerns the availability of a parity dephasing that leaves the states unchanged. Neither invariance nor a nonzero purity loss reveals whether anyone previously performed a measurement. This example separates the assumptions of the [sector bound](SQUARE_SECTORS.md) from the observed scores. Both preparations fall below that bound, so the unrestricted optimum remains open.

[A second copy](SQUARE_REPEAT.md) turns the change into a one-percentage-point loss in decoding accuracy under joint access. Local play with classical messages misses it.
