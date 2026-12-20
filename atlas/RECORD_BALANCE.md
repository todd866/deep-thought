# An equilibrium-looking memory can hold a perfect record

Imagine two recorders receiving a fair bit. Each displays zero half the time and one half the time. The first always displays the input. The second displays an independent fair bit. Looking at either display alone gives exactly the same distribution. Comparing the display with the source separates the two cases.

Both examples use the same reversible write. Flip the memory bit if the input is one. The first recorder starts at zero. The second starts uniformly random. The final state of the first recorder determines the input exactly, even though its pooled distribution is uniform.

## The accounting identity

Let the history h have probability w(h), independent of a finite memory initially distributed as P. Each history selects a permutation preserving the same positive reference distribution Q. Write Rₕ for the resulting conditional memory distribution and R for their weighted average. The Lean theorem `balance` gives

    KL(P ‖ Q) = KL(R ‖ Q) + I(history ; final memory).

The proof uses invariance of relative entropy for each conditional permutation and the finite chain rule. Zero probabilities are allowed in P and the history weights. The identity counts the correlation with the history even if the observer has discarded its label.

Under the [Gibbs assumptions](RECORD_DIVERGENCE.md), with fixed energies and temperature, `freeDrop` gives

    F(P) − F(R) = k_B T × I(history ; final memory)

with information in nats. This concerns the memory's marginal distribution. If the source is retained, the same bookkeeping includes the correlation term. This equation alone gives no heat or work for a physical implementation.

## The entire accuracy range

For H equally likely histories, assign one memory state to each history. Give the designated starting state probability s, spreading the rest uniformly over the other H−1 states. Each permutation sends the designated state to the corresponding history label. Read that label directly.

Lean proves that the pooled output is uniform for every s. Accuracy is s and mutual information equals the [sharp preparation bound](RECORD_DIVERGENCE.md). At chance accuracy the information is zero. At perfect accuracy it is ln H. For binary labels a systematically reversed answer can also carry a full bit.

A permutation acting only on the pooled equilibrium memory and preserving Q leaves that distribution fixed. With the original history available as a control, the corresponding inverse permutation restores the starting distribution. The two operations have different inputs.

## Measurement implication

Keep trial labels. Compare the measured pairs with independently shuffled pairings. The single-channel histograms cannot distinguish the two binary examples, even with unlimited data. Their joint distributions can. The assumption that the input starts independent of the memory is essential to interpreting this as newly established correlation.

[Lean proofs](RecordBalance.lean) · [Finite controls](test_record_balance.py)

Run `sh atlas/check-record-balance.sh` and `python3 -B -m unittest atlas.test_record_balance`.
