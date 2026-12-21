# A complete record can identify the state while leaving the law unknown

Choose any positive window length L. A deterministic system that can
produce every binary record of length L needs at least 2^L states.
At equality each record identifies exactly one state within the model.
If the dynamics are invertible, Lean classifies the possible next-bit
laws in these record coordinates.

Write the record as first bit a followed by suffix t. Shift the suffix
left and append a XOR g(t), where g is an arbitrary Boolean function.
This is the classical nonsingular binary feedback shift register.
The two possible first bits for each suffix must have different
successors, which leaves exactly one binary choice per suffix.
The classification is up to relabelling states by their visible records.

| Window length | Minimum states | Distinct next-bit laws | Chosen labelled examples needed |
| --- | ---: | ---: | ---: |
| 3 | 8 | 16 | 4 |
| 8 | 256 | 2^128 | 128 |
| 16 | 65,536 | 2^32768 | 32,768 |

## What observation can settle

With a uniformly sampled starting state, all laws give exactly the
same distribution on the entire L-bit record. The trace is a bijection,
and a permutation preserves uniform sampling. Complementing g reverses
the next prediction for every record. Thus for any chosen finite
horizon there is such a pair of systems. The construction depends on L.

When exact next-bit labels are available, identification is equivalent
to seeing every suffix of length L−1. One chosen record per suffix
suffices. Repeating a suffix with the other first bit adds no constraint.
This is a coverage requirement for noiseless labelled examples, not a
guarantee that one passive trajectory will visit them. Some permutations
have many separate cycles. Uniform sampling supplies the initial
randomness. The evolution itself is deterministic.

[Lean proof](LagWindow.lean) · Run `atlas/check-lag-window.sh` to audit
all fifteen theorems. See `conjugate`, `count`, `opposite`, `coverage`,
`sampleBound` and `sufficient`. Compare the stronger assumption of
[detailed balance](LAG_DEFECT.md).
