# Fewer merge steps can discard more information

Use the [threshold verifier](MERGE_READ.md) with a fixed blank state
S₀ and deterministic update Sᵢ = fᵢ(Sᵢ₋₁,Xᵢ) on mismatch bit Xᵢ.
All entropies below are Shannon bits. At an update the current input
remains available. Past inputs are unavailable. At the end charge for
resetting the state without any side information. Define the local sum

    L = Σᵢ H(Sᵢ₋₁ | Sᵢ,Xᵢ) + H(S_B).

This counts lost distinctions under a specified access rule, not the
entropy of an entire transcript. No physical temperature, reservoir,
work protocol or energy cost has been specified.

## Exact identity and independent-input optimum

By determinism the local loss is H(Sᵢ₋₁ | Xᵢ) − H(Sᵢ | Xᵢ).
Expand each conditional entropy and telescope to obtain

    L = Σᵢ [ I(Sᵢ ; Xᵢ) − I(Sᵢ₋₁ ; Xᵢ) ].

If inputs are mutually independent, possibly with different biases,
the second terms vanish. For a verifier correct on every word, write
Kᵢ for the count so far clamped to [max(0,e−(B−i)), e+1]. Two counts
have the same clamped value precisely if all remaining suffixes give
the same decision. Hence Sᵢ determines Kᵢ even when it does not
determine the true count. Expanding information by the chain rule gives

    L = Σᵢ I(Kᵢ ; Xᵢ) + Σᵢ I(Sᵢ ; Xᵢ | Kᵢ).

The second sum is nonnegative. Keeping exactly Kᵢ attains zero excess
because the next clamped count can be computed from this one and the
next bit. This minimises L among deterministic exact verifiers for
independent inputs, simultaneously for every independent input law.
The verifier fits any feasible state budget. If the decision D is
retained for the final reset, replace H(S_B) by H(S_B | D), subtracting
H(D) from every total. This saves at most one bit. The remaining cost
can still exceed one bit.

[Lean](ReversibleRead.lean) verifies suffix equivalence, the clamp
update and ledger summation under explicit entropy-balance and
information inequalities. The probabilistic chain-rule and
nonnegativity arguments above are analytical.

## Fair independent inputs, exact matching, 1,779 readings

[Distribution propagation](reset_ledger.py) on the schedule minimising
the number of [merge layers](MERGE_READ.md) gives the following values.

| States used as budget | Merge layers | Update loss | Final reset | Total bits |
|---:|---:|---:|---:|---:|
| 2 | 1,778 | 1.578 | <0.001 | 1.578 |
| 16 | 118 | 348.154 | 2.544 | 350.698 |
| 64 | 28 | 112.688 | 2.950 | 115.638 |
| 256 | 6 | 30.251 | 5.024 | 35.276 |
| 1,780 | 0 | 0 | 6.446 | 6.446 |

These are properties of particular schedules. A larger budget always
permits running the two-state rule. On fair inputs the first mismatch
usually comes early. Continuing to count after rejection builds up
variation that has no bearing on the answer.

For independent mismatch probability p, the two-state rule loses
p Σ_{i=0}^{B−1} h₂((1−p)^i) at updates, where h₂ is binary entropy.
A match preserves the previous state and a mismatch overwrites it.
Reset adds h₂((1−p)^B). A fully reversible modular count instead loses
zero at updates and pays the entropy of the binomial count at reset.

## Correlation can reverse the recommendation

Draw 010 or 111 with equal probability. Require correctness on all
eight words, including those with probability zero. With exact matching,
the two-state rule forgets one bit on the second input, which is always
one. Both final states are already known to be rejection under this law.

Alternatively keep the ordinary count for two readings, then map to
the rejection flag on the last reading. On these two words the last
bit reveals which count was present, so the final merge has zero
conditional entropy. The total falls from one bit to zero. No foreknowledge
of the realised word is needed. The last input must remain available
at that step, and resetting the input source itself is outside the sum.

[Tests](test_reset_ledger.py) check both algorithms on all three-bit
words, compare propagated results with full input tables through six
readings and verify the independent closed forms.

[Noisy parity extension](PARITY_LEDGER.md) gives a sharp memory tradeoff with independent proper marginals.
