# Timing changes which infinite histories are distinguishable

Use the [same fixed oscillator system](ALIGNED_TAIL.md) and scalar sensor

    Y(t) = Σⱼ 5⁻ʲ cⱼ sin(5⁻ʲ t),   |cⱼ| ≤ 1.

An observed sequence y fits a history if the sum of squared errors over
all scheduled readings is finite. There is no probability assumption.

| Schedule | Exact readings | Finite total squared error |
|---|---|---|
| Geometric | Unique history | An infinite tail can hide under any positive budget |
| Geometric with phase revisits | Unique history | At most one history fits, even with no known budget ceiling |

Both take a first reading at P₀, then one per stage. Define Pₖ = (2π/5)5ᵏ.
At stage n the first schedule uses Pₙ₊₁. The second uses Eₙ = Pₙ₊₁ + Pᵢ,
where i is the first coordinate of Lean's natural-number unpairing of n.
This enumerates every pair (i,m) exactly once. The extra first reading
can be discarded for the second schedule. The theorem `relative` proves
Eₙ/Pₙ₊₁ → 1. The absolute shifts are unbounded, so the result does not
establish robustness to clock jitter.

## Why they differ

At Pₖ every mode faster than k contributes zero. Fix the first N
coefficients and use their readings as a common record. The remaining
error is bounded by both (5/4)5⁻ᴺ and (5/4)5⁻ᵏ. Multiplying the bounds
and summing gives a total squared error at most (125/64)5⁻ᴺ for every
choice of the infinitely many remaining coefficients. Exact inversion
still works, but it depends on increasingly small signals.

At Eₙ the first n+1 modes instead reproduce their phases at Pᵢ.
The discrepancy in the whole reading is at most (5/2)5⁻⁽ⁿ⁺¹⁾. Every i
reappears infinitely often. Any square-summable error tends to zero, so
each subsequence converges to the original exact reading at Pᵢ. The
earlier injectivity theorem then identifies every coefficient.

The result concerns uniqueness in the infinite limit. It gives no
uniform finite deadline for recovery. Persistent errors bounded only
per reading still permit the earlier ambiguity on both schedules.
The [binary schedule](BinaryRead.lean) also uses phase revisits for a
different complex-valued signal and threshold readout.

[Lean proofs](EchoBudget.lean) · [Numerical checks](test_echo_budget.py)

Run `sh atlas/check-echo-budget.sh` and
`sh atlas/check-tests.sh -p test_echo_budget.py`.
