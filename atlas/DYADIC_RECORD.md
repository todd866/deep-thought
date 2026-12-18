# Two clocks with the same rate and an arbitrarily long common record

For positive integer n, emit the parity of the exponent of two in n.
The bits begin 0,1,0,0,0,1,0,1. Odd indices emit zero and doubling
an index complements its bit. Let C(n) count the first n emissions.

This example isolates a topological distinction. The state can be an
infinite binary counter with the low digits defining neighbourhoods.
Adding one with carries is invertible (subtract one) and preserves the
first digit at which two states differ. The readout looks for the first
one, counting from the low end. At the all-zero state either choice
of output is discontinuous since powers of two approach zero with both
exponent parities. The orbit sampled from index one never hits zero.
The model assumes an ordered sequence of increments.

## One ambiguous event supplies both completions

[Lean](PhaseEcho.lean) now proves `crossingPairs` and `crossingDrift`.
Take two records indexed by the integers agreeing except for a unit
difference at zero. Let L(i), R(j) count the nearest i preceding and
j following symbols. A crossing count is L(i)+h+R(j) or one more, at
length i+1+j. Include the empty block separately.

Assume each crossing count occurs once somewhere entirely on each
side at its own length k. Start at the beginning of the left copy and
end just before the right copy. These two segments differ by one.
Dropping the left copy or appending the right copy leaves a block
still containing the distinguished site. Thus both new counts remain
in the crossing family. They need fresh copies on both sides, supplied
by the same premise. Every observed sequence containing all these
crossing counts has unbounded absolute error against every constant
rate by the [return argument](RETURN_WITNESS.md).

For the dyadic example extend the bits symmetrically to negative indices.
Both choices at zero recur in either tail. Choose a central index ±2^q
with q of the required parity and 2^q larger than both block radii.
For 0 < |t| < 2^q the exponent at ±2^q+t equals that at |t|, since
factoring out its power of two leaves an odd number. Hence the entire
desired word occurs. For a geometric isolated jump, the two tails
come from the orbit through the boundary point. Every finite completion
persists on an open patch on its respective side. Both tails and every
dense forward observation visit both patches. These applications of
the symbolic premise are analytical.

## An independent exact drift calculation

The abstract recurrence premise can be bypassed in the binary example.
The doubling rule gives C(0)=0 and C(n)=floor(n/2)−C(floor(n/2)).
With E(n)=3C(n)−n we obtain E(2n)=−E(n), E(2n+1)=−E(n)−1.
Consequently |E(n)| is at most the number of binary digits, giving
limiting density 1/3. Write N_k = (4^k−1)/3. Then

    E(N_k) = −k,       E(2N_k) = k.

At any fitted rate λ the errors at these two indices satisfy
[C(2N_k)−2N_k λ] − 2[C(N_k)−N_k λ] = k. At least one absolute error
is therefore ≥ k/3, attained as a worst-case value on the pair at λ=1/3.
[Lean](PhaseEcho.lean) defines C by halving and checks binary increments,
the doubling identity, the alternating-index formula (N defined by
N₀=0 and N_{k+1}=4N_k+1), and `dyadicDrift` without recurrence assumptions.

## Periodic alternatives

Fix K ≥ 0 and M = 2^K. Keep every bit except possibly at multiples Mj.
There emit the parity of K XOR the indicator that 3 divides j. This
uses only a finite cyclic counter of period 3M, with an invertible step.
It agrees up to index 2M−1, then differs at 2M.

To verify the common rate, unfold the halving recursion K times.
The scaled error E is a signed sum of K low bits plus (−1)^K times
the tail error at floor(n/M). The replacement changes only that tail,
whose new error is 3 floor(j/3)−j in [−2,0]. Thus every prefix of the
periodic version has absolute count error ≤ (K+2)/3 at rate 1/3, and
exactly M pulses occur in a period. This bound depends on K.

At K = 17 the first 262,143 bits coincide. Even if the start is sampled
uniformly from a common integer window of length divisible by M, the
probability of any difference in N successive readings is at most
min(1,N/M), since the window must encounter a multiple of M. This
comparison allows a different finite counter for each horizon. It
does not give one periodic counter matching the infinite sequence.

[Tests](test_dyadic_record.py) check the two recurrences, crossing copies,
periodic counts, coupling bound and the first disagreement. The periodic
comparison, asymptotic density and topology remain paper arguments.

[Sharp cycle sizes](DYADIC_CYCLE.md) improve the finite construction
and give minimum state counts for arbitrary horizons.
