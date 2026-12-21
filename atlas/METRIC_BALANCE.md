# Counting every event can still hide the wiring

[MetricBalance.lean](MetricBalance.lean) strengthens the observation model from [MetricHistory](METRIC_HISTORY.md). The observer now knows how many hidden updates occurred between visible events. In particular they can record each successful update as A, B, or H, where H means an unidentified hidden site. No elapsed duration or probability distribution is supplied.

## A family with arbitrary hidden edges

Two visible sites A and B are each connected to all n hidden sites. There is no direct A–B edge. Choose any subset of the possible edges among the hidden sites. Start all counts at zero. A site may increment by one whenever all adjacent counts will still differ by at most one.

For fixed n ≥ 1 all these graphs admit exactly the same visible count and hidden total histories, of any length. The Lean theorem arbitraryWiring includes snapshots after every successful update. The earlier path versus cube example can be distinguished by total work. This family survives that extra observation.

The proof redistributes each cumulative hidden total by successively incrementing a least-loaded site. The resulting counts differ by at most one, so they satisfy every possible hidden edge. They stay within the original visible constraints because all hidden sites share the same visible neighbours. The construction is monotone in the cumulative total, so it matches successive snapshots along one run. The reach theorem supplies the intervening legal updates. The more general indistinguishable theorem allows a different common distance from the hidden group to each visible site.

## What can distinguish the graphs?

Consider the word consisting of n−1 hidden events, then A, B, H. Until A and B act the hidden sites cannot repeat. One site j remains untouched and the first n−1 events have (n−1)! possible orders for each j. At the final H either j acts or a site i distinct from j acts a second time. The latter case is legal exactly when i and j have no edge, as proved by edgeTest for the resulting counts.

If m edges are missing, the number of labelled schedules for this word is therefore

    (n−1)! × (n + 2m).

The counting argument is on paper. The Lean formalisation covers the history equivalence and the edge test. For four hidden sites the same HHHABH record has 24 schedules with all links and 96 with none. These multiplicities are not probabilities. A statistical inference would need a specified scheduling law.

## Checks

Run `sh atlas/check-metric-balance.sh` for the Lean axiom audit. Run `python3 -B atlas/check_metric_balance.py` for independent edge-based enumeration of all 75 labelled hidden graphs with one through four sites, every feasible word up to seven events, and the multiplicity formula. All 64 four-site graphs give the same 215 words including the empty word.
