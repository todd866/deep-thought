# Who gets to use a reversible clock?

Two clocks have identical hardware capacity and identical behaviour
during every protected trial. Leave them running and sample one of
their 820 configurations uniformly. How long until the clock can
begin a fresh trial after a mismatch?

| Consecutive observations, including now | Fast return | One long cycle |
| ---: | ---: | ---: |
| 1 | 1 of 820 | 1 of 820 |
| 30 | 30 of 820 | 30 of 820 |
| 410 | 30 of 820 | 410 of 820 |
| 820 | 30 of 820 | 820 of 820 |
| Time between starts on the ready orbit | 30 updates | 820 updates |

**A clock can become accessible from every configuration without
using more memory.** In this example, changing only what happens on
transitions that produce a mismatch trades rapid repetition on a
special orbit for a longer wait that always ends.

The distinction matters when interpreting a long observation. A
researcher on the fast orbit sees a restart every 30 updates. Of the
other possible starting configurations, 790 never see one at all.
Both observations are consistent with one reversible law.

## What qualifies as ready

The [entry problem](REPAIR_ENTRY.md) uses one bit and a hidden register
H. A fixed permutation acts on their product. A start has a clear
bit, a mismatched predecessor and the required initial phase. From
that state the device must report the phase and clear the bit on
every update for N updates, for every schedule with up to r external
flips just before updates. The example has N = 28, r = 1 and period
L = 4. It needs 410 hidden states, hence 820 full configurations.

We count all qualifying starts. Waiting is passive, without further
disturbances, and the initial configuration counts as observation one.
Readiness is a property of what the gate would do under all allowed
trials. [Recognising it](REPAIR_PROBES.md) is a separate task. Even
the complete passive cycle can leave every repair response open.

## The exact access bound

Let M(t,r) be the number of binary strings of length t with at most
r ones. For 1 ≤ L ≤ N, the minimum hidden capacity for a start after
a mismatch is

$$
D = \sum_{j=0}^{L-1} M(N-j,r) + \binom{N-L+1}{r+1}.
$$

For uniform sampling of the **entire finite configuration space**,
the sharp probability of reaching any qualifying start in k observations is

$$
\Pr(\text{at least one start}) \le \min\{1,k/(2D)\}.
$$

One device attains equality for every k simultaneously. Even when
every configuration eventually reaches a start, the worst wait is
at least 2D − 1 updates. Summing the tail bounds gives a mean wait
of at least (2D − 1)/2. The single cycle attains both. The example
has worst wait 819 and mean wait 409.5 updates.

### Why more ready states cannot improve the odds

For each ready register, count the longest allowed histories in each
phase and every shorter history that spends the entire flip budget.
These are exactly the D histories charged in the entry proof.

Rewind from a corrected endpoint. For equal lengths we recover both
the script and its initial register. For different lengths, the
common phase forces at least one whole lap of difference. The shorter
charged history has therefore used every permitted flip. Its starting
register has a mismatched predecessor, so the longer history would
need one extra flip immediately before their common suffix. This
exceeds the budget even if the histories began in different registers.

Thus B ready registers require at least BD hidden states. Each
observed instant has exactly B possible initial configurations leading
to a start there, by invertibility. The union of k such sets has at
most kB members. Divide by twice the hidden capacity.

### Why the bound can be reached

In the [reduced history construction](repair_entry.py), every
corrected output already has its predecessor fixed. Following these
edges backwards shortens the recorded word until a mismatch appears.
The fixed edges therefore form paths. Every path starts at a
mismatch. Some paths consist of just that one state.

The free outputs are precisely those mismatches. Link each path end
to the next path's start, including the last back to the first.
The resulting permutation visits every configuration once. The fast
device instead links the path containing the blank back to itself.
Both choices preserve every transition whose output must be correct.

The Lean proof joins two cycles at a time by exchanging incoming
edges at mismatches. The executable implementation joins the paths
directly. Both leave the corrected edges intact.

## Who supplies the clock origin?

With a common origin every trial has the same required phase at
step zero. Suppose instead that the observer retains the initial
reading and asks only whether the phase has advanced by t modulo L
after t steps. The corresponding sharp access probability is

$$
\min\{1,k/(2M(N,r+1))\}.
$$

It is independent of L. Ignoring phase altogether gives an upper
bound by the one-phase result. To attain it, couple a one-phase
repair device to an independent L-phase dial advancing every step.
The number of configurations and the number of usable starts both
grow by L. Their ratio stays fixed. The observer's reference is
supplied separately. The dial and reference still require resources.

For two protected updates, two phases and one allowed flip, the
best single-observation probability with a specified phase is 1/10.
With relative timing it is 1/8. In the latter device two of 16
configurations qualify. Requiring a particular origin in that same
device leaves only one of 16.

## What the physics would need to supply

Uniform sampling is one invariant law. Concentrating on the fast
orbit gives another. The [stationary spacing bound](REPAIR_ENTRY.md)
allows a frequency as high as 1/(N+2) under the latter law. The
configuration count explains why the same number need not describe a
uniformly placed observer. Neither calculation determines which law
a physical system realises. The long cycle removes the need to select
an initial orbit for eventual access. Its wiring and the order of
updates are still supplied.

[RepairAccess.lean](RepairAccess.lean) proves the packing bound,
window bound, single-cycle construction and sharp relative-time
result. The waiting-time averages are consequences of the window
bound. [Executable gates](repair_access.py) and [tests](test_repair_access.py)
check the comparison from the transition tables, including the
predecessor of each candidate, every allowed disturbance pattern and
the undisturbed waiting times.

~~~sh
sh atlas/check-repair-access.sh
sh atlas/check-tests.sh -p 'test_repair_*.py'
~~~
