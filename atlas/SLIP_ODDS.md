# Different fastest times, equal probability of attaining them

For the [transit recurrence](SLIP_TRANSIT.md), choose the same downstream
preparation in both copies, independently uniform over the 14 phases at
each site. Fix the timing layout. The source paths must give different
neutrality readings at the first sampled source value. One can use 2 and
0 at the boundary with site 1 moving first.

At distance D ≥ 1, let F count timing disagreements. Among the 14^D
downstream preparations, exactly 14 × 8^(D−1) give different endpoint
phases at the earliest possible deadline. Exactly 8^D give different
endpoint neutrality readings, the distinction the next rotor uses.

| Direction | Earliest update | Probability of phase difference then |
|---|---:|---:|
| Forward | D + F | (4/7)^(D−1) |
| Inverse | D − F | (4/7)^(D−1) |

Thus the 302-site alternating example has probabilities about 1.23 × 10⁻⁷³
at its respective deadlines of 401 and 201 updates. This is a comparison
of two experiments, each with a fresh uniform downstream ensemble.
It gives no estimate of the median crossing time or eventual success.

## Why every extra relay costs the same factor

Before the first possible difference, both copies have received the same
kicks. The new site's common starting phase translates both trajectories.
When the two incoming control readings differ, the kicks differ by six
positions in one direction or the other. Every one of the 14 phases then
gives a phase difference. Only eight put exactly one copy at a neutral
phase. The neutral set {2,5,9,12} and its translate by six are disjoint.

The upstream path can depend on every earlier site. Fixing that path
leaves the same number of successful extensions. Summing over the
previous starting states yields the product law without assuming
independence of the evolving signals. The initial phase choices are
independent by hypothesis.

[SlipOdds.lean](SlipOdds.lean) defines the trajectory for every assignment
of phases, checks it against reachability, and counts using finite sums.
The final coordinate in space is stored first in the assignment vector.
The probabilistic claim applies to this recurrence. An independent test
enumerates all 38,416 tails for each direction and both clock layouts of
the five-rotor permutation, including the source and actual timers.

Run atlas/check-slip-odds.sh and python3 -B -m unittest atlas/test_slip_odds.py.
