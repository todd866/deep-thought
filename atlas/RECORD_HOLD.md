# The preparation cost of a lasting readout

A finite system follows one permutation F. Let Q be any strictly positive
stationary reference distribution and P the prepared distribution. The
target R and reader C are fixed functions of the full state. At each
prepared start x require C(F^j x) = R(x) for every j from 1 through L.
Let α be the probability under P that C(x) initially differs from R(x).

For positive L the following sharp bounds hold in bits.

| Source requirement | Minimum possible D₂(P ‖ Q) across systems |
| --- | ---: |
| Recover the original value, allowing the source to change | α log₂ L |
| Additionally R(Fx) = R(x) everywhere | α log₂(L+1) |

The minima are attained for 0 < α < 1. At the endpoints the same values
follow by retaining only the corresponding branch below. Any fixed device
can require more. For a fair bit initially independent of the reader,
α = 1/2. At L = 1024 the first bound is five bits of preparation for
one bit of output. This measures distinguishability of ensembles, without
requiring five additional physical memory cells.

For stationary Gibbs Q at thermal scale τ = k_B T the excess free energy
of P is at least τ times the bound in nats. This is a resource present at
preparation. The proof does not imply heat production, irreversible
erasure, work per update, or a cost for simply leaving an existing bit
alone. The global dynamics can preserve all that free energy.

## Why duration enters

Classify every valid start as a change B or an already correct start A.
Write w = L, or L+1 with an invariant source. After either kind of valid
start there can be no new B at offsets 1 through w−1. At offsets below L
two successive readings already agree, so a new change is impossible.
At offset L an invariant source still agrees with the reading.

Along any trajectory, the indicator of A now plus the number of B starts
at offsets 0 through w−1 is at most one. Stationarity gives
Q(A) + w Q(B) ≤ 1. Weight Q by one on A, w on B and zero elsewhere.
The resulting measure has mass at most one. Comparing P with this measure
by the logarithm inequality gives D(P ‖ Q) ≥ α ln w. When the weighted
measure is normalised and used as P, equality holds.

## Attainment with a reversible internal phase

Under Q choose the active branch with probability α and otherwise the
idle branch. Choose a fair bit b and uniform phase j modulo w independently.
Increment phase each step. In the idle branch keep b fixed and use b for
both source and reader. In the active branch use one of two rules.

* For a changing source, set R = 1−b and C = b. Toggle b on departure
  from phase zero. From phase zero the next L readings give the initial
  target, then the bit toggles again.
* For an invariant source, set R = b and keep b fixed. Read 1−b at phase
  zero and b otherwise. There are L correct readings before phase returns.

Both rules are permutations. Prepare P by setting phase zero only in
the active branch, leaving the branch and bit probabilities unchanged.
This multiplies the active start probabilities by w. Its relative entropy
is exactly α ln w. At α = 1/2 all four initial target/reader pairs occur
equally often. Preparation selects timing conditional on branch and
need not bias either visible bit. The model supplies the target, phase
structure and iteration rule. It does not derive them from microscopic
physics or require spatial locality.

[Lean](RecordHold.lean) proves the exclusion, capacity, preparation and
Gibbs bounds plus the algebraic equality for the weighted measure. The
explicit family above is a paper construction. [Tests](test_record_hold.py)
check both versions through selected lengths up to 1000 and enumerate
all four-state permutations with binary source and reader for L = 1…5.
This extends the [uniform-start pulse result](RECORD_PULSE.md).

Run `atlas/check-record-hold.sh` and `python3 -B -m unittest atlas/test_record_hold.py`.
