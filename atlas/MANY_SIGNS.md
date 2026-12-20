# Replacing many readings with one across any finite number of states

A symmetric sensor reports one of n labels. The true label is R times
as likely as each individual wrong label, with R > 1. Its accuracy is
R/(R+n−1). The wrong labels share the remaining probability equally.

**One reading with ratio H can reproduce the full distribution of t
independent readings at ratio R exactly when H ≥ Rᵗ**, for every n ≥ 2.
The decoder can use independent randomness. The result holds separately
under each true label, so it needs no prior.

For a sensor that is 75% correct, the required accuracy of a single
replacement for two readings depends on how the errors are distributed.

| Possible labels | Individual ratio R | Minimum replacement accuracy |
|---:|---:|---:|
| 2 | 3 | 90% |
| 4 | 9 | 96.43% |
| 10 | 27 | 98.78% |
| 100 | 297 | 99.89% |

The ratios compare one correct label with one particular alternative.
A long run of identical reports is highly diagnostic when errors are
spread over many alternatives. Exact simulation must preserve even
these rare sequences. Matching average classification accuracy alone
is a different requirement.

## The decoder

For one output word let pᵢ denote its probability under hidden state i.
Given a strong report i, emit that word with probability

    kᵢ = ((H+n−1)pᵢ − Σⱼ pⱼ)/(H−1).

The rows sum to one. [Lean](ManySigns.lean) proves the nonnegativity
criterion for any finite observation and proves by induction that
Σⱼ pⱼ ≤ (Rᵗ+n−1)pᵢ for independent symmetric readings. A constant
word attains the extreme likelihood ratio Rᵗ. This proves necessity
and sufficiency. It also explains why testing a single mixed word can
miss a failure of the full decoder.

This extends the [binary comparison](BIAS_EDGE.md) to multiple states
for fixed independent readings. The adaptive hierarchy theorem still
assumes two hidden states. No oscillator realisation of the many-label
sensor is assumed.

Run `sh atlas/check-many-signs.sh` and
`sh atlas/check-tests.sh -p test_many_signs.py`.
