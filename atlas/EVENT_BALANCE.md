# Which parts of a computation need a clock?

[Clock gates](CLOCK_GATE.md) use a periodic schedule. Here the inputs are
directed changes, each with a register value before and after. Some changes
are marked as events. The rest should hold the register fixed. This leaves
the number and duration of hidden changes unspecified.

## An exact finite-history constraint

Fix one proposed update g. Call a symbol missing if no input to g produces
it. Let U count events that begin with any missing symbol. Let F count
incorrect updates at events plus changes of register between events. Along
any connected path of observed changes from s to t, Lean proves

    U + [t missing] ≤ [s missing] + F.

Brackets are zero or one. At most one use of a missing symbol can come from
the initial preparation, even if g misses many symbols. Each additional use
requires another discrepancy. For a closed path the endpoint terms cancel.
There is no distribution, equilibrium assumption, global time coordinate or
bound on the size of the hidden system in this inequality.

Take a one-bit reset g(0)=g(1)=0. One prepared 1 can be reset for free in
this accounting. Resetting a 1 a hundred times on one path requires at least
99 other discrepancies. A deliberate reload counts as a register change
between events if it is left out of the instruction set. A repeated reset
of an already-zero bit incurs no such cost. The count measures omitted
operations and errors, with no claim about joules or heat.

## Balance without a regular schedule

Now sample a directed change. Suppose the register has equal before and after
probabilities for each subset of symbols. A stationary evolution supplies
this condition, but the condition concerns only this register. For any
subset B, the absolute difference between the probability of an event
starting in B and the probability of an event ending in B is bounded by the
probability of a silent register change. These are joint probabilities
before conditioning on the event.

Consequently the probability of an event using a missing symbol is at most
the total discrepancy probability. For a finite register, if every symbol's
event input probability exceeds that budget, g must be a permutation.
This removes the clock optimality assumption from the earlier conclusion
when the register holds between events. The earlier model allowed arbitrary
register changes between scheduled samples. Neither model implies the
microscopic dynamics are reversible.

## What event order contributes

For a supplied family of deterministic updates, deleting silent holds leaves
the result unchanged. Lean also proves that counts of each instruction
determine the final register for every word and every initial register
exactly when the updates commute pairwise. For example, swap 0 with 1 and
swap 1 with 2. Starting at 0 the two orders give 2 and 1. Both gates are
reversible. No duration data are needed to distinguish the orders. The
distinction need not survive every later operation.

This is a criterion for when order matters to a computation. It still takes
direction, event labels and the register as given. Deriving those from
unlabelled physical relations is an open part of the programme.

Run atlas/check-event-balance.sh and python3 -B -m unittest atlas.test_event_balance.
