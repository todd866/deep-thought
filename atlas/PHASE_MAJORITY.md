# When capacity forces alignment

An odd number N of binary inputs must produce one majority bit. Each yes
adds a fixed shift to a shared phase. The shifts may differ by contributor.
Each no leaves the phase unchanged. All additions commute and can be undone
given the input. Only the final phase is read. This is the [triangle vote](TRIANGLE_VOTE.md)
aggregation problem under a particular physical abstraction.

**At the smallest possible noiseless capacity, all contributors must
produce the same shift. The final phase distinguishes every possible
count and forgets exactly which contributors supplied it.** The agreement
is forced by the task and the capacity constraint. It is a condition on
any successful design, not a process that makes oscillators synchronise.

## A bound with noise

Suppose the total phase error can be any of d distinct shifts and the
majority must be correct for every input and allowed error. Any finite
abelian group used as the accumulator needs at least (N+1)d states.

Order the voters and consider prefixes of length zero through N voting
yes. Two prefixes differ by a nonempty block. If two noisy phases agree,
subtract the common prefix. The block now looks like no votes at all.
Add the same outside votes to both. A large block already wins alone.
For a smaller block choose exactly (N−1)/2 outside yes votes. The block
now changes the answer, contradicting agreement of the readings.
The N+1 prefixes therefore require disjoint sets of d phases each.

A cyclic phase with (N+1)d positions attains the bound. Each yes advances
d positions. Number the error offsets from zero to d−1, then divide the
reading into consecutive blocks of size d. For symmetric errors −r to r,
use d = 2r+1 and a fixed initial offset r. Nine votes require ten positions
without noise, or thirty with one position of uncertainty either way.
This is a net error bound. Independent errors at each step can accumulate.

## Why the contributors align

At equality the prefix error sets fill the entire space. Exchanging the
order of two consecutive voters changes only one intermediate prefix.
Its allowed phases must fit exactly into the space vacated. With one
allowed offset the two shifts are equal. Adjacent exchanges force
agreement throughout. In particular, the noiseless group must be cyclic
because repeated additions of a single shift visit every state.

This argument allows arbitrary final readers. It assumes fixed additive
updates and no side memory. Reversibility of each shift says nothing
about the energy cost of the implementation. The model does not cover
general analogue devices, noncommuting dynamics or biological mechanisms.

[Lean](PhaseMajority.lean) checks the lower bound, cyclic construction,
adjacent exchange and exact count equivalence. [Alignment tests](test_phase_alignment.py)
include a four-state noncyclic control and an unequal-weight example with
spare capacity. Run `sh atlas/check-phase-majority.sh` and
`sh atlas/check-tests.sh -p 'test_phase_*.py'`.
