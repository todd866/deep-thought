# A reusable record can govern transitions without changing the snapshot

Let X consist of m independent uniform blocks of size M each, independent
of a finite register with distribution r. Apply any permutation to the
joint state. Denote the output blocks by Yᵢ and the register law by s.
The permutation may include many interactions. No bath or spare memory
is hidden outside the joint state.

For a law p on k outcomes, put D(p) = log k − H(p). Lean uses natural
logarithms. Divide by log 2 for bits. The [proof](ReuseEntropy.lean)
establishes

    Σᵢ D(Yᵢ) + D(s) ≤ D(r).

This follows from finite Gibbs inequality, subadditivity and conservation
of joint entropy. Zero probabilities are allowed. For n-bit blocks the
within-block total correlation is at most the corresponding deficit since
the sum of the n single-bit entropies is at most n bits. This last
interpretation is a paper consequence. A prepared bit can therefore leave
at most one bit of summed within-block correlation, less any deficit
remaining in the register. The [parity exchange](ARROW_SUPPLY.md)
attains this limit.

## A stronger return test

Write L = M^m and P(y,b) for the full output law. The initial law is
r(b)/L. The theorem displacement gives an exact identity

    Σ_{y,b} (P(y,b) − r(b)/L)² = (2/L) Σ_b r(b)(r(b) − s(b)).

Expand the square. A permutation preserves the sum of squared masses,
and the cross term depends only on the outgoing register marginal.
Consequently returning just the distribution of the register forces
the **entire joint distribution** back to its initial form. This
conclusion includes correlations across blocks and with the register.
It does not imply that any individual trajectory returned.

## What a trajectory reveals

Keep bit r fixed. On each step XOR every channel with r. Each full
snapshot of the channels is uniform for either choice of r. A comparison
of just one channel at two consecutive steps reveals r exactly, at every
step. Theorems keep, snapshot and transitionRead formalise this example.

The same distinction can govern arbitrarily many transitions. All the
comparisons recover the same bit. Storing their results requires
additional observer memory. The example assumes a step index and a
controller already coupled to each channel. It supplies neither a
mechanism for forming that coupling nor a cost for observing it.
Nonuniform initial blocks, initial correlations and extra reservoirs
change the resource accounting. Heat, physical time and spontaneous
organisation remain separate questions.

Run atlas/check-reuse-entropy.sh and python3 -B -m unittest
atlas.test_reuse_entropy. Tests cover every permutation of three bits
at register probabilities 0, 1/4 and 1/2, two successive three-channel
parity exchanges and the two-snapshot decoder.

[What an internal observer must remember](TRANSITION_ERRORS.md) proves
the cost of supplying the two-snapshot comparison and shows why a
persistent rule can still defeat a finite reversible reader.
