# Two matching snapshots and a difference at the next update

In the [thermal parity model](PARITY_THERMAL.md), equilibrium observations
of any proper subset of the visible bits look uniform. Now hold every
visible bit except one fixed and start at equilibrium. Compare the
selected bit before and after repeated heat-bath updates.

| Update rule at β = log 19 | Change after one opportunity | Change after two |
| --- | ---: | ---: |
| Keep the hidden bit fixed and redraw the selected bit | 9.5% | 9.5% |
| Redraw the selected and hidden bits together | 17.195% | 17.195% |
| Redraw both with probability 100/181, otherwise wait | 9.5% | about 13.75% |

Change means disagreement with the starting value. The first and last
rules match even conditional on the starting visible state, with its
hidden bit distributed according to equilibrium. The second observation
interval separates their predicted probabilities. A single trajectory
does not reliably identify the rule.

## Where the difference comes from

Put q = exp(−β). For any fixed other bits, one value of the selected
bit gives a valid record. Order the hidden states to place the lowest
energy first. The two rows of unnormalised weights are (1, q²) for
validity and (q, q) for invalidity.

Resampling inside each column preserves the hidden bit. Its equilibrium
change probability is H = 2q/(1+q)². Joint resampling uses the row sums,
giving J = 4q(1+q²)/(1+q)⁴. Both preserve equilibrium. At β = 0 each
full redraw gives a 50% change probability.

Set a = (1+q)² / (2(1+q²)). Attempting a joint redraw with probability
a matches both one-step conditional change probabilities of the first
rule. After two independent opportunities, at least one redraw occurs
with probability 1 − (1−a)². The last redraw determines the final state.
Thus the excess change probability over the fixed-hidden rule is
(1−a)H, strictly positive for q ≠ 1.

[Eleven Lean theorems](ParityMotion.lean) · Run `atlas/check-parity-motion.sh`.
The proof checks the conditional weights, balance, rates and two-step
algebra. Independent redraws and the update schedule are model assumptions.
The time variable counts update opportunities. No physical clock rate,
equilibration mechanism or experimental evidence is inferred.
