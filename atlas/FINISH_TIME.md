# When does saving memory force one answer to arrive late?

Four inputs produce the same four answers, with the same frequencies,
in two different arrangements. Input zero also serves as the blank
symbol while the device is working. The first positive step on which
the display is nonblank gives the answer. The device must wait until
at least step 100. It has no deadline.

[A reversible calculation that tells time](BRANCH_TIME.md) replaces
the minimum wait with a local communication constraint.

| Answers for inputs 0, 1, 2, 3 | Fewest states | First answer steps at that minimum |
| --- | ---: | --- |
| 1, 1, 2, 3 | 301 | 100, 101, 100, 100 |
| 2, 1, 1, 3 | 401 | 100, 100, 100, 100 |

**The first arrangement saves 100 states by delaying one answer
by a single step.** At the minimum the delay is compulsory. In the
second arrangement all four answers must arrive together at the
minimum, even though the specification never asks for synchrony.

In the first device, input 1 can move directly to the state used to
prepare input 0. From then on they follow the same path and give the
same answer. The shared state occurs at age one on the first run and
age zero on the second. Even someone inspecting the full state cannot
tell those ages apart. In the second device the same move would give
the wrong answer. Although inputs 1 and 2 agree on their answer,
neither can visit the other's preparation during the wait. Its
nonblank label would end the run.

## What is assumed

A finite autonomous device has one fixed permutation of its internal
states. Every symbol x in an alphabet of size n has a designated
preparation displaying x. One symbol z doubles as the blank. At all
positive steps before its first answer the device must display z.
Every run must eventually answer with b(x), always different from z.
The earliest permitted answer is L ≥ 1. Nothing is required after
the first answer. In Lean H counts the mandatory blank steps, so
L = H+1. Even L = 1, with no mandatory blank steps, is covered.

The update order and a minimum wait are supplied. The device gets
no step counter, deadline or release command. The choice of completion
times is part of the optimisation. The argument concerns memory
capacity, without any claim that physical systems minimise this cost.

## Exact prices

Let d count symbols absent from the answer table. Call the blank's
answer shared if some x other than z satisfies b(x) = b(z).

| Requirement | Minimum internal states |
| --- | ---: |
| Blank's answer is unique | nL + d |
| Blank's answer is shared | nL + d − L |
| One age decoder for all inputs | nL + d |
| Equal completion times for all inputs | nL + d |

With a shared answer every minimum device chooses exactly one
nonblank input sharing that answer, takes it to the blank preparation
in one step, and answers it at L+1. All remaining inputs finish at L.
If several inputs qualify, the delayed one can be chosen among them.

## A clock without equal completion times

A common clock here means one function of the internal state that
returns the elapsed step count for every run, from preparation until
just before its first answer. A periodic phase elsewhere in the
machine says nothing by itself about age relative to preparation.

**Any valid device admits that clock exactly when no run reaches a
preparation again before answering.** An early visit forces the same
state to have ages zero and greater than zero. In the other direction,
if two runs meet at unequal ages, undo the younger age. This gives an
early visit to a preparation. At equal ages reversibility recovers the
input as well. In this model the ability to decode age is equivalent
to being able to decode the pair (input, age).

The only possible early visit is to the blank preparation. If it occurs
after i steps, the run must answer exactly i steps later than the blank
input does, with the same answer. Consequently either equal finishing
times or a unique answer for the blank input suffices for a common
clock, at any state count. When the answer is unique, the runs may
have unequal durations and still mark their ages unambiguously.

## Why the prices are sharp

Follow each preparation to the first positive visit to any preparation.
The [record matching theorem](RECORD_FIT.md) shows that the resulting
links permute the preparations and their lengths sum to at most the
device size. Count a link by its destination.

1. A link that waits until the answer takes at least L steps. An
   absent answer symbol takes at least one extra step to reach.
   Summing gives nL + d.
2. Only the incoming link to z could arrive early. It would normally
   cost L+1 because z is absent from the answers. It can cost just
   one step if its source shares the blank's answer. This saves at
   most L. Equality forces every other link to pay its exact minimum.
3. The ordinary bound is attained by answering every input at L
   using the [fixed finish construction](RECORD_FIT.md). To attain the
   saving, choose a qualifying input u. Change just its step-L answer
   to blank in that construction. The original answer remains present
   via z. The minimum construction now sends u to the preparation of z
   in one step. Thus its first nonblank answer occurs at L+1, and is
   the required b(z) = b(u).

If blank were a separate symbol with no preparation of its own, the
particular shared state responsible for the saving would be unavailable.
The calculation also relies on recognising the first nonblank as final.
A separate ready signal changes the specification.

## Checks

[FinishTime.lean](FinishTime.lean) proves the lower bounds, attainment,
timing constraints and clock criterion. [finish_time.py](finish_time.py)
builds the machines and follows their orbits to the first answer.
The [tests](test_finish_time.py) independently enumerate 441,932 candidate
devices, including those that fail to answer. With n = 2, 3, 4 they
check all permutations and displays through 5, 7, 6 states respectively,
at earliest steps 3, 2, 1. They also check the constructions for every
blank and every nonblank answer table through five symbols at L = 3.

```sh
sh atlas/check-finish-time.sh
python3 -B -m atlas.finish_time
sh atlas/check-tests.sh -p 'test_finish_time.py'
```
