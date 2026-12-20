# When a network protects a collective reading

Extend the [line layout](MOMENT_LAYOUT.md) to any finite network of m
positive and m negative sites, m > 0. A link means the disturbance at
its endpoints differs by at most d > 0. The readout error is the sum of
positive-site disturbances minus the sum of negative-site disturbances,
divided by 2m. Lean works with the unnormalised difference.

[MomentNetwork.lean](MomentNetwork.lean) proves that the best possible
worst-case absolute error is d/2. A network attains it **exactly when
the opposite-sign links admit a perfect matching**. Additional links
between sites of the same sign cannot repair a failed matching.

## A witness when matching fails

Given a matching, sum the m paired differences. The bound is attained
by setting every positive site to d and every negative site to zero.
Conversely, by Hall's marriage theorem a failed matching gives a subset S
of positive sites with fewer than |S| distinct negative neighbours.
Assign 2d to S and d to the other positive sites. Assign d to the
negative neighbours of S and zero elsewhere. Every link respects its
bound, including every possible same-sign link. The unnormalised error
exceeds md by d times the shortage of partners.

## Exact cost of tolerating lost links

For every set S of positive sites and every smaller set T of negative
sites, count the links from S to negative sites outside T. Protection
survives any r cross-link losses exactly when every such count exceeds r.
Deleting all those links would confine S to too few partners.

For 0 ≤ r < m, the minimum cross-link count is **m(r+1)**. Each positive
site needs at least r+1 links to avoid isolation. Number both groups
cyclically and choose r+1 distinct offsets. Each offset supplies a full
matching. Any r deletions leave at least one offset untouched.

For 50 sites per group, 150 suitably arranged cross-links suffice for
any two failures. Fewer cannot guarantee protection. The signed readout
stays fixed. The surviving matching certifies its bound without requiring
the sites to find new partners.

This model concerns spatial bounds on disturbances. A lost link removes
a bound. It does not simulate biological repair, site loss or changing
coupling dynamics. The results use standard matching theory and make
no claim of mathematical priority.

Run `sh atlas/check-moment-network.sh` from the repository root.
