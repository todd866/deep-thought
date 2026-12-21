# Can finite records establish permanent memory?

Take 10,000 states, one reporting failure and all others success. The
first device cycles through all 10,000. In the second, the failure and
the 99 states immediately preceding it form a cycle. The other 9,900
states stay fixed. Both updates are permutations.

Start either device in **any named state**. Its first 100 readings,
including the initial one, agree exactly with the other device. Yet
under uniform sampling the chance of staying correct forever is zero
in the first and 99% in the second. A longer observation can distinguish
them. For any preassigned finite horizon one can build such a pair.

## An exact classification

The data consist of a length N ≥ 1 binary clip for every state of a
finite system. The unknown update is a permutation. Keep the state
space, its labels and the entire table of clips fixed. Call an initial
state clean if its clip is all ones. Permanent means that the whole
future from that state reads one, including the present. The underlying
state may move.

* If no clip is N−1 ones followed by zero, every clean start must be
  permanent. Sliding the clip by one cannot introduce a first error.
* If that clip occurs, **any subset of the clean starts** can be exactly
  the permanent set of another compatible permutation.

This is stronger than matching a histogram. The same starting state
produces the same clip across compatible devices. Knowing the hidden
transition graph, being able to observe intermediate state identities,
requiring one connected orbit, or imposing specific physical equations
can remove this freedom. Failure to see a rare clip in sampled data
does not establish its absence.

### The construction

Exchange the incoming arrows to any two states that agree on their
first N−1 labels. Every length N clip survives. After one update at
most N−1 readings remain, and induction handles repeated encounters.
For any clean state, exchange the arrows to it and its successor. It
becomes a fixed point. Repeat for all clean states.

Now use a state displaying N−1 ones then zero as the insertion point.
Insert an unwanted fixed point just before it by the same exchange.
That point now reaches the error. The insertion point retains its
clip, so repeat as needed. No previously failing orbit becomes perfect.
[Lean](ClipSurgery.lean) uses n = N−1 in the finite classification.

## Can feedback create a permanent record?

The [blank observer](BLANK_ORBIT.md) assumed repeated input with no
feedback. Include the observer, environment and any feedback in a joint
state. Fix a measurable test G of a correct record, including the target
in the state if needed. Assume a stationary probability law for the joint
update. This part permits infinite state spaces and noninvertible updates.

Let c(j) be the chance of j consecutive successes and s(j) the chance
of a failure immediately followed by at least j successes. Stationarity
and set subtraction give

    s(j) = c(j) − c(j+1)
    N s(N) + c(N+1) ≤ c(1).

The second line sums the first and uses decreasing s(j). Repeating a
failure followed by exactly N successes attains equality. In particular,
if occupancy is 60% and a fresh record must survive 100 steps, its
stationary start rate is at most 0.006 per step. An entry followed by
permanent success has probability zero. The same holds for an entry at
any finite time by stationarity and a countable union.

These results fit together. A stationary ensemble can contain permanent
records, yet the rate of newly entering them is zero. A specially
prepared nonstationary ensemble can behave differently. Whether an
actual physical record has such a preparation is a separate question.
The calculation assumes an order of updates and assigns no heat cost.

## Checks

Run atlas/check-clip-surgery.sh for 14 audited Lean results. The last
theorem treats a permanent entry at the next step. The countable-union
extension above is on paper. Run python3 -B -m unittest
atlas.test_clip_surgery to enumerate compatible permutations independently
through six states, test the budget on binary cycles through length nine
and reproduce the 10,000-state example.
