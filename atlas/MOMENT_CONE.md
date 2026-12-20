# Exact noise threshold for a local collective read

[Lean](MomentCone.lean) sharpens the [adaptive lower bound](MOMENT_FEEDBACK.md)
for two-sided nearest-neighbour interactions. The address k is known and
the amplitude there is ±1. All other amplitudes can independently range
over [−1,1]. A layer updates all modes in parallel. Each output depends
only on its old value and its immediate neighbours, and must stay bounded.
Between layers the observer may read the zeroth moment repeatedly and
choose subsequent layers based on the replies.

For t ≥ 1 layers and adversarial error of magnitude at most ε per reading,
a guaranteed correct decision exists exactly when

    ε < G(k,t) = ∑ 25⁻ʲ   over max(0,k−t) ≤ j ≤ k+t.

Equality already permits ambiguity. The threshold is the sensor weight of
the entire region the target could have influenced. For k = 4 the values
rounded to six significant digits are

| Layers | Threshold |
| ---: | ---: |
| 1 | 0.0000666624 |
| 2 | 0.00166667 |
| 3 | 0.0416667 |
| 4 | 1.04167 |
| 5 | 1.04167 |

Before reaching index zero, another layer gives access to a mode with
25 times the previous leading weight. After reaching it, the next layer
adds only the weight at the far edge. From four to five layers the exact
increase is 25⁻⁹.

## Why this is sharp

Take two inputs that differ only at k. After d layers of identical
decisions, their differences are confined to the radius-d interval.
Their sensor readings differ by at most twice its weight. At ε ≥ G(k,t)
the midpoint is always an admissible reply for both. Induction over the
decision tree keeps their transcripts and final answers identical.

Conversely, propagate the target to both neighbours at every layer,
keep its original value, and clear everything outside the growing
interval. The final moment is exactly ±G(k,t). One sign test suffices.
The runnable lemma checks that every policy admits an execution for
nonnegative error allowances.

This construction overwrites the other amplitudes. The impossibility
bound also applies to reversible local controllers, but whether they can
achieve this threshold is a separate question. The result uses the chosen
geometric weights and ideal local control. It makes no assumption about
how long a physical layer takes or how much energy it costs.
