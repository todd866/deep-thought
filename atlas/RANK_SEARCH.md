# Feedback reaches the full margin in four binary comparisons

The [fixed bank](RANK_CEILING.md) needs 22 simultaneous scalar readings
to recover one of twelve levels at the maximum worst-case noise margin.
If the reference pair can be chosen after each answer, at most four
opposing pairs suffice. That is eight scalar readings over up to four
rounds. A reusable pair needs access to all eleven threshold settings.

Start with levels 0 through 11. Test the threshold between 5 and 6.
Keep the indicated half and repeat, splitting the remaining interval
as evenly as possible. Its maximum size goes from 12 to 6 to 3 to 2
to 1. A difference of opposing readings cancels the shared offset.
Only its sign is used. Four binary answers are necessary in the worst
case because any shorter binary decision tree, padded to three answers,
has at most eight leaves. This lower bound concerns binary feedback.

## What can change between comparisons?

The level must persist. Phase can vary by up to π/24 − d from its centre
in each round, with 0 < d ≤ π/24. Gain can change above a positive floor G.
Offset can change arbitrarily. Both are shared within each pair. Each
scalar error must have magnitude strictly below G sin d.

A Reader specifies potential replies for every remaining round count
and threshold. The search evaluates only the selected branch. Above
the margin one table of analogue replies fits both levels 0 and 1.
Even access to the entire table cannot guarantee recovery. The result
does not assume a probability law or cover unbounded phase drift,
switching costs, or motion between levels during a search.

[Lean proof](RankSearch.lean) · Run `atlas/check-rank-search.sh`.
The six theorems cover one comparison, bisection, four-round recovery,
binary capacity, indistinguishable replies and the sharp margin.
