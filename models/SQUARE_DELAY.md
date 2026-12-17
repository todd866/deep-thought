# Square-root memory for a nearly optimal quantum reader

In the [hidden-clock game](SQUARE_QUANTUM.md) fix 0 < q < 1, the probability that a later tick is active. Fix a fraction 0 < η < 1 of the best possible bias (twice success minus one). After n later ticks the minimum number of qubits required to reach that fraction is **Θ(√n)**. Constants can depend on q and η. Exact equality requires ⌈(n+1)/2⌉ qubits. The distinction matters because optimal bias itself decays as n^(−1/4).

Use the same rules throughout. Two fixed unitary gates act on the whole memory, idle is identity, the initial state is maximally mixed on half the space, and the reader has no reference or input log. Gates and readout may be designed for the deadline. No circuit size or control precision bound is imposed.

## A lower bound from entropy of the channel

Write P,Q for the conjugations, E=(P+Q)/2, D=(P−Q)/2 and A for the initial traceless involution. For a known count k the bias bₖ = ‖E^k DA‖₁/d is nonincreasing by convexity and unitary invariance of trace norm. The memory dimension is d.

For analysis only, apply E^k on one side of a normalized maximally entangled state of dimension d by d. Call the result Jₖ. Let U,V be the corresponding states for E^k P and E^k Q. Each has the same entropy as Jₖ, because the initial gate can be transposed onto the untouched side. Their average is Jₖ₊₁. The observable sign(E^k DA) on the first side times the transpose of A on the second has norm at most one and expectation bₖ on the signed difference (U−V)/2. Thus ‖U−Jₖ₊₁‖₁ and ‖V−Jₖ₊₁‖₁ are both at least bₖ.

In natural logarithms the increase S(Jₖ₊₁)−S(Jₖ) is the average of the two relative entropies to the mixture. By [quantum Pinsker's inequality](https://fenix.tecnico.ulisboa.pt/downloadFile/1407993358931417/Quantum%20Information%20Theory%20%5BMark%20M.%20Wilde%5D%20%282017%29.pdf#page=347) this is at least bₖ²/2. Summing and using S ≤ 2 log d gives ∑ bₖ² ≤ 4 log d. Monotonicity now yields bₖ² ≤ 4 log d/(k+1).

With K binomial(n,q), the unknown-count bias b is at most E[b_K]. Consequently

$$ b² ≤ 4\log d\, E[1/(K+1)] ≤ 4\log d / ((n+1)q). $$

The exact last expectation has numerator 1−(1−q)^(n+1) over (n+1)q by integrating the binomial generating function. With wₖ = Pr(K=k), the squared optimal bias V = ∑ wₖ² is of order 1/√n by the [binomial bounds](SQUARE_IDLE.md). Thus log₂ d ≥ η² V (n+1)q/(4 log 2), giving the lower order claimed above.

## A lossless delay with m stored coordinates

Use m real coordinates plus a port. In one tick pass the port through m sections. Each section maps its old coordinate y and incoming scalar u to

$$ (y',u') = (a y + c u, c y - a u), \qquad c=√(1-a²), \quad 0<a<1. $$

The resulting matrix O is orthogonal. Use conjugations acting on anticommuting axes by O and by O preceded by a sign flip on the entering port. This takes ⌈(m+1)/2⌉ qubits. Pad by an unused axis if needed to have an even number. Each section is a reflection, and on an even set of Clifford axes a reflection normal to a unit vector v is implemented by conjugating with Ω times the corresponding linear combination of axes. Indeed this combination squares to identity and conjugation by Ω negates all axes. Start A on the port axis.

In the [norm recursion](SQUARE_QUANTUM.md), E erases the incoming port coordinate before O and D keeps only that coordinate before O. Therefore the weighted perturbation is obtained by driving the initially empty sections with wₙ,…,w₀ in order. Keep the last outgoing port along with the m final coordinates. Anticommutation makes the bias the Euclidean length of this vector. Its squared length is V minus the sum of squares of all earlier outgoing ports. This scalar computation evaluates the density difference. No external weight stream is supplied to the physical gates.

## Why order √n sections suffice

Let Y(z) be the series of outgoing ports, extending the driving sequence by zeros. Summing the one-section recurrence and cascading gives

$$Y(z)=(q+(1-q)z)^n [(z-a)/(1-az)]^m.$$

For 0 < r < 1 the loss from the first n coefficients is at most r^(−2n) times the angular average of |Y(r exp(it))|² by orthogonality. Choose fixed h ≥ 1 and L ≥ 1, then for sufficiently large n set r=exp(−h/n), δ=L/√n, a=1−δ and m=⌈20L√n⌉.

* For |t| ≤ δ the squared section modulus is 1−(1−a²)(1−r²)/|1−ar exp(it)|². The denominator is at most (δ+h/n)²+t² ≤ 5δ². The numerator of the subtracted fraction is at least δ h/n. Thus all m sections together have squared modulus at most exp(−4h). The driving polynomial has mean square at most V at radius r. Including r^(−2n) gives loss at most exp(−2h)V on this arc.
* Elsewhere each section has modulus at most one. For r ≥ 1/2 and |t| ≤ π, the driving polynomial has squared modulus at most exp(−2q(1−q)nt²/π²), by expanding its squared base. After rescaling t by √n the remaining loss divided by V is at most a constant depending only on q times exp(2h) times the Gaussian tail outside [−L,L].

Choose h large and then L large to make total relative squared loss below 1−η². This proves the upper bound without optimizing constants.

## Finite certificates for q = 1/2

| Later ticks | Exact optimum qubits | Construction qubits | a | Certified fraction of optimum bias |
|---:|---:|---:|---:|---:|
| 256 | 129 | 17 | 3/4 | ≥ 99.8000% |
| 1,024 | 513 | 33 | 7/8 | ≥ 99.7735% |
| 4,096 | 2,049 | 65 | 15/16 | ≥ 99.7576% |

The minimum finite sizes could be smaller. Run `python3 -B -m models.square_delay`. The [certificate](square_delay.py) uses unnormalized integer binomial coefficients with squared norm binom(2n,n). It stores c y and rounds both section outputs down. For a=p/d each rounding pair perturbs the unscaled two-coordinate vector by at most d+1 since c ≥ 1/d. The circuit on stored coordinates and all time ports is orthogonal. Thus the norm of the discarded outputs increases over the computed norm by at most (d+1)m(n+1) in the worst direction. Squaring that upper bound and dividing by total input energy bounds relative loss. This controls arithmetic in the certificate. Hardware noise remains unmodelled.

The [tests](test_square_delay.py) compare against rational recurrences, check generating coefficients and enumerate the actual one-qubit gates for every three-symbol input word through four later ticks. The asymptotic proof has not been machine checked.

[Paired delay sections](SQUARE_SPECTRUM.md) improve the finite bounds and attain a sharp limiting bias at fixed signal rank.
