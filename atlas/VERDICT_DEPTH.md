# How long can a reversible recorder hide a failure?

A recorder must keep showing the first answer through ten appearances
of that answer. It can receive any number of competing answers or
silences. Each input acts by a fixed permutation and the display is
a function of the recorder state. We can prepare the same blank for
each trial and inspect the display after every input.

The [minimum recorder](FIRST_VERDICT.md) needs 21 states for two
answers. Adding one state let a faulty device pass the earlier tests.
What would settle the question if we knew only an upper bound on
its size?

| At most this many states | Interruptions to allow | Longest trial needed | Trials in the general suite |
| ---: | ---: | ---: | ---: |
| 21 | 1 | 11 | 42 |
| 22 | 2 | 12 | 482 |
| 23 | 3 | 13 | 4,002 |

**Each extra state adds exactly one input to the worst case for
detecting a failure.** The number of different trials can grow much
faster. The length bound is sharp. The trial counts are for one
explicit suite. At 21 states the earlier proof saves a trial.

## The general result

Let A be a nonempty finite alphabet of answers. Give each answer a
positive budget r(a), counting the first write. Let s be a nonnegative
integer. Assume the recorder has at most

    1 + Σₐ r(a) + s

states. For each possible first answer a, test histories with at most
r(a) appearances of a and at most s+1 other inputs. These other inputs
are the interruptions. They include silences **before** the first
answer. The display should remain blank until that first answer and
then show a throughout the allowed history.

Passing these finite tests is equivalent to keeping the promise on
histories with arbitrarily many interruptions. A violation always has
a witness of length at most r(a)+s+1 for some a. The bound applies to
the number of inputs from preparation. The preparation itself is
also inspected.

A stronger conclusion concerns the hidden states. Every allowed
history of a passing device reaches exactly the same internal state
as some history with at most s interruptions and no more appearances
of the first answer. The shorter history preserves whether a write
has taken place. The two histories can therefore be followed by the
same input without losing a distinction the recorder will need.

## Why the hidden state count controls the test

Fix a. Let Bᵢ contain the states reachable using at most i copies of
a and at most s+1 interruptions, with only silence before the first a.
Include the blank. For a recorder that passes the tests, every one of
these states displays blank or a.

1. Each other answer b occupies at least r(b) distinct states on its
   uninterrupted trial. A repeated state on that trial would, by
   reversing the repeated input, identify a nonblank position with
   the blank. Different answers occupy disjoint sets. Subtracting
   those states leaves at most r(a)+s+1 states for the largest set, B at i = r(a).
2. Applying a to Bᵢ puts its entire image in Bᵢ₊₁ when i < r(a).
   The image has the same size by injectivity. Every image state
   displays a, so the prepared blank adds at least one more state.
   Working back from the final bound gives |Bᵢ| ≤ i+s+1.
3. A tested path with i copies of a and s+1 interruptions visits
   i+s+2 positions including its start. Two must share a state.
   Cut out the intervening loop. The equal displays prevent a cut
   from crossing the first write. If the cut removed only copies
   of a, apply the same argument with the smaller i. Eventually a
   cut must remove an interruption.

This gives a way to continue indefinitely. Keep a short representative
of the current state. Append the next input, use the tested promise,
then shorten again. The induction keeps the representative within the
test budget. It does not require anyone to observe or reconstruct the
hidden state. Lean uses a shortest representative with neither count
increased and proves that its prefixes occupy enough distinct states.

## A device that waits until the last possible input

For two answers with equal budget k and any s ≥ 0, take states
0 through 2k+s. Zero displays blank, states k through 2k−1 display
pass, and all the others display fail. Silence fixes every state.
Each answer rotates the listed cycle, fixing everything outside it.

* Fail cycles through 0, 1, …, k−1, 2k and back to 0.
* Pass cycles through 0, k, k+1, …, 2k+s and back to 0.

Give k failures first. The display shows fail at state 2k. Each
subsequent pass advances through one more state still showing fail
until pass number s+1 returns the recorder to blank. No allowed
history can expose an error earlier. Lean checks this construction for
every positive k and every s, including zero.

Consequently, with no upper bound on hidden capacity, any fixed
finite collection of allowed trials can be passed by a faulty
reversible recorder. With a bound, the finite experiment certifies
this particular memory property. It need not identify the mechanism
inside the recorder.

## Reproduction

The [proof](VerdictDepth.lean) imports [FirstVerdict](FirstVerdict.lean).
See `certification`, `witness`, `at_limit`, `sharp` and `earliest`.
The [suite generator](verdict_depth.py) streams maximal trials and
checks every prefix. Every shorter test extends to one of these by
adding missing copies of the answer and interruptions. For d = s+1
and m answers, the number of trials is

    sum over a and h = 0, …, d of binomial(r(a)−1+h, h) × m^h.

Here h interruptions follow the first write. The other d−h inputs
are initial silences. There are m choices for each later interruption.

The [tests](test_verdict_depth.py) compare coverage with direct word
enumeration, and compare the verdict with an independent search of
reachable states for 41,472 four-state recorders. That check covers
every triple of input permutations with the prepared blank, one
representative of each answer and all three choices of spare label.
The tests also include unequal budgets, silent preparation drift and
the delayed failures above.

~~~sh
sh atlas/check-verdict-depth.sh
sh atlas/check-tests.sh -p 'test_*verdict*.py'
~~~

[One preparation for an entire reversible experiment](VERDICT_RETURN.md)
removes the need to reset the recorder between trials. Counting visits
to a blank display can recover the exact hidden starting state, even
when several states display blank.
