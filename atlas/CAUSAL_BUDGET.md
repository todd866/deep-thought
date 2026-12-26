# What advance information buys a clock

[Variation clock](VARIATION_CLOCK.md) recovered optimal relative duration
from total change. How much does it cost to act before that total is known?

Consider a stream of identical unit transfers. The last one can be number
1, 2, 4, …, 2ⁿ. Before learning whether the stream ends, a controller
irrevocably allocates a positive duration to the current transfer. The
durations must fit a unit budget even on the longest stream. Unused time
after stopping is idle. Cost is the sum of squared transfers divided by
their individual durations. Compare with an informed controller, which
pays m² for m transfers by using equal durations 1/m.

## Exact result

For N = n+1 possible stops, the smallest achievable worst-case cost ratio
is **1 + (N−1)/3**. No single constant covers arbitrarily many doublings.
With q ≥ 1 possible advance messages about the endpoint, the ratio becomes

    1 + (ceil(N/q) − 1)/3.

| Possible stops | Advance information | Worst-case ratio |
|---|---|---:|
| 1, 2, 4, 8 | None | 2 |
| 1, 2, 4, 8 | Short (1 or 2) versus long (4 or 8) | 4/3 |
| 1, 2, 4, 8 | Exact stop | 1 |

The message is external information available before allocation. Saving
more of an identical past cannot distinguish these continuations. The
cost of producing or sending the message is outside the comparison.

## Why the rate is sharp

Group transfers into blocks ending at possible stops. A block of length L
allocated duration b costs at least L²/b, with equality at uniform speed.
Every deterministic causal policy has the same prefix allocations until
the corresponding stop. Thus replacing each block by its uniform version
never increases cost at any allowed stop. This also works within a message
class by applying the argument to its longest path.

Let bᵢ denote block shares. At consecutive doublings, the cost ratio starts
at 1/b₀ and updates to (previous ratio + 1/bᵢ)/4. With R = 1+n/3,
spend 1/R on the first block and 1/(3R) on each subsequent block. This
uses the whole budget and achieves ratio R at every stop. The same
construction works starting at any first length.

For the lower bound even with skipped stops, scale shares by a proposed
ratio cap R to get sᵢ = R bᵢ. Divide actual cumulative ratios by R to get
yᵢ ≤ 1. If a is the previous length divided by the new one, a ≤ 1/2 and

    yᵢ ≥ a² yᵢ₋₁ + (1−a)²/sᵢ.
    9 sᵢ + 4 yᵢ ≥ 3 + 4 yᵢ₋₁.

The first block gives 9 s₀ + 4 y₀ ≥ 13. Summing and using yₙ ≤ 1 gives
R ≥ Σ sᵢ ≥ 1+n/3. Every partition into q messages has a class with at
least ceil(N/q) stops. Consecutive groups of at most that size attain
the bound. Interleaving stops cannot improve it.

## Removing the shared deadline

If duration is priced locally at p² per unit instead of capped globally,
a nonzero transfer x minimises x²/t + p² t at t = |x|/p. This works for
every continuation. It assumes a common price scale. The penalty above
arises from committing scarce time before the endpoint is known.

[Lean](CausalBudget.lean) verifies the block inequality, exact recurrence
optimum, unboundedness, sparse lower bound, finite message capacity and
local pricing identity. The policy-to-block reduction and combination
into the advice formula are the paper argument above. No law of nature
selecting the budget, order or price is assumed proven.

Run `atlas/check-causal-budget.sh` and `python3 atlas/test_causal_budget.py`.
Tests include Gemini-assisted exact fraction checks and explicit schedules
for every message count up to ten possible stops.
