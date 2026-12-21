# Redundancy in readouts of a single phase

Choose a finite code of phases on the unit circle. Channel j reports hⱼ times
the phase modulo one, with hⱼ a positive integer. Require every pair of
codewords to remain exactly antipodal in at least one surviving channel after
any s channels disappear. The code must be chosen before the loss.
Equivalently each pair has more than s antipodal witnesses.

Write hⱼ = 2^ℓⱼ mⱼ with mⱼ odd. If r distinct levels ℓ have more than s
channels each, the exact maximum is **2^r**. Thus d channels buy at most
⌊d/(s+1)⌋ bits. Distinct odd multiples at each chosen level attain that budget.

| Six readouts | No loss | Any one loss |
|---|---:|---:|
| 1, 2, 4, 8, 16, 32 | 64 | 1 |
| 1, 3, 2, 6, 4, 12 | 8 | 8 |
| Six freely chosen binary coordinates | 64 | 32 |

Entries count messages. In the last row the 32 even-parity strings work
because distinct ones differ in at least two positions. Deleting a fixed
coordinate leaves only 32 strings, giving the upper bound. The first row
still permits 32 messages if the missing channel is known *before* encoding.
The collapse concerns a single code robust to every possible deletion.

## Why joint coding cannot evade the bound

Multiply the input difference by the product of all odd factors. Every
antipodal witness survives at its pure power of two because the extra
multiplier is odd. Once a doubled phase hits a half turn, its next doubling
is zero modulo one. All witnesses for that pair therefore share one level.
It must have at least s+1 channels. Recording which half circle contains
each scaled phase at each such level separates every pair, giving the bound.

For attainment choose a bit at each surviving level ℓ and sum the bits
weighted by 2^(-ℓ-1). At the largest differing level all lower contributions
become integers after scaling. Every channel at this level sees a half turn.
Lean uses the equivalent existence construction in HarmonicOrder.

## Scope and checks

This quantifies the cost of constraining many outputs to one coherent phase.
Exact antipodality is a stringent discrimination rule. Arbitrarily precise
phase readings, smaller separation thresholds, unknown errors, independent
phases and dynamical noise pose different problems. No physical law or
novelty claim follows from this model.

Run atlas/check-harmonic-backup.sh for the six Lean theorems and axiom audit.
Run python3 -B -m unittest atlas/test_harmonic_backup.py for a separate
16-point grid search over 330 four-channel multisets and five loss budgets
each, plus the six-channel examples. The continuous upper bound comes from Lean.
