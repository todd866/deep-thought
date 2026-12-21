# Identical histories on different networks

For m ≥ 3 take two groups of m hidden sites. Compare all cross-group edges
with two cliques joined by a matching. The hidden triangle counts are zero
and 2 binom(m,3). A and B both touch every hidden site and do not touch each
other. Start all counts at zero and increment a uniformly chosen local
minimum, ties included. Report A, B or H.

## An exact correspondence

An event at level n is a site's (n+1)st increment. It requires the events
one level below at every site in its closed neighbourhood, including itself.
On odd levels swap each hidden site with its matched partner. This depends
on the site's own count, independent of the global step. Adjacent levels
now agree on matched indices and reverse the group test on unequal indices.
This exchanges the two dependency relations. The involution preserves
every label and every event level, including whether an event is a first
appearance. At a reachable cut each site has at most one ready event and
a global minimum supplies one. Thus for finite groups the ready set is
finite and nonempty. Corresponding histories have equal probability.
Summing over a given anonymous word gives equal laws at every finite horizon.

[Lean](MetricTwist.lean) proves the local rule, update, correspondence and
path weights. The counting argument below is on paper. Lean checks the
final subtraction. [Exact enumeration](check_metric_twist.py) checks the
two-step law by missing sets for m = 3 through 8.

## The first useful comparison

Give hidden sites a uniformly random permutation of persistent names each
run. Put t = m+3. Minimum degree m+2 forces the first t events to be
distinct, uniformly ordered. Each missing set U of m−1 sites has probability
p = 1/binom(2m+2,m−1). At t+1 a repeat has the same law in both networks.
The correspondence preserves its occurrence and the earlier hidden
positions are exchangeable. Neither visible site can repeat this early.

At t+2 ask whether the last two sites agree. Visible contributions match
by the correspondence. For a hidden match the two visible sites must
already have fired, and the first of the pair must be a fresh site j.
A third firing would need both visible sites to fire twice. The remaining
m−2 missing sites must be non-neighbours of j. There are 2m choices of j
and m−1 ways to choose that subset. After j there are m choices, the
remaining missing sites and two eligible repeaters (the complement of the
missing indices in the appropriate group). Before j, in the bipartite
case U lies in one group so there is one eligible repeater. In the clique
case U meets both groups so there are none. The excess for matched cliques is

    2m(m−1)p [1/((m−1)m) − 1/m²] = 2p/m.

This is the full total variation gap. The correspondence preserves the
fresh/repeat flags. If t+1 repeats, it exhausts the sole eligible repeater
and the next event is fresh. If t+1 is visible, earlier hidden positions
remain exchangeable. Only a fresh hidden j following both visible sites
can distinguish the laws. Here the only shift is between repeating j and
repeating one of the m+1 earlier hidden names, equally by symmetry. All
such prefixes have equal weight by random naming and uniform order.

## Memory at the last boundary

As in [the six-site case](METRIC_OPTIMAL.md), the encoder sees the prefix
and the decoder sees only its saved state and the last name. Put n = 2m.
For full separation a response set must contain j and exclude all m+1
earlier hidden names (orient the test toward matched cliques). A set of
size s covers at most s binom(n−s,m+1) prefix types. This is maximal at
s=1 by the consecutive ratio (s+1)(n−s−m−1)/(s(n−s)) wherever both
counts are positive. There are n binom(n−1,m+1) types. Thus n states
are necessary and storing j suffices, with any fallback on other prefixes.
With two states, each response set separates at most m² ordered pairs
(j,earlier name). All n(n−1) pairs carry equal weight. Complementary
balanced halves attain the bound 2m²/[n(n−1)] = m/(2m−1) of the gap.

Run with `sh atlas/check-metric-twist.sh` and
`python3 -B atlas/check_metric_twist.py` from the repository root.
