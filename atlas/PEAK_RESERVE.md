# Preparing a clock entirely through correlations

A pair of registers can begin perfectly correlated and finish independent, while together giving an exact record of every advance and retreat. This is a statement about an ensemble. A single final pair reveals the history through its difference. Across histories, every pair occurs equally often.

## How much preparation?

Use the [reversible peak detector](PEAK_STARTS.md), initialized at a peak and allowed to fall at most one step behind. It must recognise every new high through N inputs and answer one more hypothetical advance. Write M = F(N+2). For any finite machine, a uniform initial state has probability at most 1/M of being ready for every legal continuation. Let P be any initial law supported on ready states and Q the uniform law. Aggregating relative entropy over the support B gives

    KL(P ‖ Q) ≥ −ln Q(B) ≥ ln M.

At N=20 this requires 14.11 bits relative to uniform. For equal-energy states and thermal scale τ = k_B T, the excess of the model free-energy functional is at least τ ln M. This is a preparation resource. The dynamics supply no heat measurement, reset protocol or guarantee of thermodynamically reversible implementation. Logical invertibility alone cannot establish zero dissipation.

## Achieving equality with uniform components

Choose the [minimal machine](PeakCapacity.lean) and label its M states by residues modulo M using a bijection e. Give the ready state label zero. Pick a uniform r independently of the input. Store state s as

    A = r,    B = r + e(s) mod M.

Initially A=B. Each input acts by decoding B−A, applying the detector permutation, then re-encoding with the same A. This is a permutation of the entire pair space. Its output flag reads the difference. Every conditional row and column marginal given a fixed history remains uniform. The dynamics require access to both registers. No isolated register reads the history from a single snapshot. A time series of B can reveal changes.

The prepared law is uniform on M of the M² pairs, attaining ln M nats of preparation entirely as mutual information. Independently drawing both registers instead leaves just one ready difference among M. This comparison holds register sizes and individual distributions fixed.

## Where the correlation goes

There are M legal length-N histories by splitting words according to their final sign. [Rewind](PeakMemory.lean) recovers each history from the final detector state and N. So at minimum capacity these histories label the final states bijectively. This last counting argument combines the paper word count with the Lean decoder.

Let W have any distribution over those histories. For the final pair, given A the second register is a relabelling of W. Consequently, in bits,

    I(A;B) = log₂ M − H(W)
    I(A;W) = I(B;W) = 0
    I((A,B);W) = H(W).

Thus every bit of input entropy removes one bit of mutual information between registers and adds one bit of information about the history to the pair. For uniform histories the two registers finish independent. For a fixed history their mutual information stays maximal. The uniform distribution on legal words need not come from independent fair signs. Gemini independently derived the correlation balance during review.

## Verification

[PeakReserve.lean](PeakReserve.lean) proves the preparation and free-energy inequalities, reversible encoding, correctness on supported starts, marginal sums, price, uniform mixture and relative entropy identity for arbitrary mixtures. The Shannon equations above are the finite-distribution interpretation. Run `atlas/check-peak-reserve.sh`. [Tests](test_peak_reserve.py) enumerate every mask and legal word through N=10 and check the biased entropy balance through N=9. Run `python3 -B atlas/test_peak_reserve.py`.
