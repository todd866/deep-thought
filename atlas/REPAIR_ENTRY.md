# What does it cost to arrive ready?

A four-phase clock can keep a flag clear for 28 updates despite one
flip at any position. The [minimum device](REPAIR_CLOCK.md) returns
to the same blank every four clean updates. Its ready cycle cannot
be entered from anywhere else by running the device undisturbed.

What changes if we give it more memory?

| Requirement, in addition to the 28 protected updates | Minimum hidden states |
| --- | ---: |
| Report the phase and correct the flag | 110 |
| End the first clean lap in a different hidden state | 204 |
| Reach the exact blank from a mismatched input | 410 |
| Also generate that mismatch internally and return as soon as possible | 410 |

**The last device runs for 28 clean updates, displays a mismatch on
update 29, and returns to its exact starting state on update 30.**
This is a complete reversible cycle. No signal arrives to reset it.

There is a physical distinction here. The device can supply the event
that brings it back to readiness. We still put it on an orbit that
contains readiness. An invertible finite system cannot attract
unrelated states onto that orbit.

[Choosing a longer return](REPAIR_ACCESS.md) allows all 820
configurations to reach the same ready state. The two devices agree
on every protected trial and differ in who can begin one.

## What is a start?

Use the [same gate and phase specification](REPAIR_CLOCK.md). One
fixed permutation U acts on a bit and a hidden register. The ready
configuration is (0,b). During the protected trial, an external
disturbance may flip the bit just before the gate. The bit must be
zero after each update. The hidden state displays the phase, cycling
every L steps. Every schedule with at most r flips in N updates is
allowed, where 1 ≤ L ≤ N. Every hidden degree of freedom available to
the device counts towards its size.

The extra condition for **entry through a mismatch** is that some x
satisfies U(1,x) = (0,b). A mistuned input can now reach the exact
ready configuration. There is exactly one such predecessor. The gate
has no separate signal telling it what produced that input.

## Why a mismatch costs 300 extra states

Write M(d,r) for the number of allowed histories of length d. The
earlier clock bound C counts the longest histories in each phase.
Entry through a mismatch has the sharp cost

$$
C(N,L,r) + \binom{N-L+1}{r+1},
\qquad C(N,L,r) = \sum_{j=0}^{L-1} M(N-j,r).
$$

Rewind from a corrected state. Each inverse step recovers the last
flip and the previous register. Two histories ending at the same
state must therefore agree on their common suffix. The extra initial
portion of the longer history must have taken the blank back to
itself. Its last input must have been a mismatch.

Now take any shorter history that already spends all r flips. There
is no flip left to pay for that return. Each such history at a depth
t from 0 to N−L needs its own extra state. Summing the counts gives
the binomial term. For N = 28, L = 4 and r = 1, the surcharge is
1 + 2 + … + 24 = 300.

To attain the bound, choose a return word of L−1 zeros followed by
one. Store a history after repeatedly removing that word from its
beginning. Appending the final one to the initial L−1 zeros returns
the device to the empty history. Every other stored nonempty history
has a unique predecessor obtained by dropping its last bit. Removing
a whole lap preserves the phase. The remaining unused inputs can be
paired bijectively with mismatch outputs.

The reduction never merges two equal-length histories from the same
start. Knowing how many steps were taken tells us how many whole
return words to put back. The timing reference matters for decoding.

## Why a longer lap can be cheaper

Just requiring a different state after the first clean lap has cost

$$
\min\left\{ C(N,L,r)+\binom{N-L+1}{r+1},\quad
\sum_{j=0}^{\min(2L,N+1)-1} M(N-j,r) \right\}.
$$

Run the inverse gate from a cleared bit at the blank. At each step
read the previous input bit and retain the previous hidden state,
again using a cleared bit for the next inverse query. These queries
need not describe an actual past. They reveal which past a successful
history would require.

* If the first L inverse queries contain a one, any two coincident
  histories of different lengths differ by at least one lap. Their
  extra prefix has to contain that one. The same surcharge applies.
* Otherwise a return to the blank in L inverse steps would give a
  clean forward return, contrary to the requirement. Histories one
  lap apart therefore cannot coincide. The last two laps of depths
  need distinct states, truncated at depth zero.

Both options can be built. The second uses a hidden clock of twice
the period, displaying only the phase within a lap. If the horizon
is shorter, count exactly through N. With one flip, two phases and
four protected steps, the mismatch route costs 12 states and the
longer clock costs 14. The cheaper design depends on the task.

## A frequency limit independent of storage size

Sample the undisturbed evolution under any invariant probability
law for which the update and start event are measurable. Count a
start when the previous bit was one, the current bit is zero and
the current register can handle every allowed future trial. Count
**all** such ready registers, even if there are several.

The current bit and the next N bits must be zero. No second start
can occur in the next N+1 steps because it would need a preceding
one. Averaging this disjointness over stationary samples gives

$$
\Pr(\text{start after mismatch}) \le \frac{1}{N+2}.
$$

This part holds even for infinite hidden spaces. The fastest finite
construction hits the bound under uniform sampling on its return
orbit. Route the first clean history of length N to the mismatched
predecessor of the blank on the next update. This edge was free.
One step later the cycle closes. During a disturbed trial the first
N steps are still protected. The return on step N+2 is guaranteed
for the undisturbed run only.

This complements [Clock Starts](CLOCK_STARTS.md). Here the preceding
mismatch supplies the reference event. The proof assumes ordered
updates and a specified way to identify that mismatch. It supplies
no initial distribution, energy budget or mechanism for creating a
physical arrow of time.

## Verification

[RepairEntry.lean](RepairEntry.lean) proves the capacity bounds,
attaining constructions, spacing, stationary inequality and fastest
cycle. [The executable gate](repair_entry.py) uses a reduced history
as a state name. [The tests](test_repair_entry.py) independently
enumerate reachable corrected transitions up to state renaming
through five steps. They also exercise every legal schedule and
verify invertibility and the clean return through six steps.

~~~sh
sh atlas/check-repair-entry.sh
sh atlas/check-tests.sh -p 'test_repair_*.py'
~~~
