# When a clock can drive a register

A successful start is defined by a whole future run of readings. An internal
device normally cannot consult that future. Can it recognise the start now?

For an exact clock (e = 0, N ≥ 1) at the stationary frequency limit, **the
current reading is zero exactly at successful starts**, almost surely.
A false zero would exclude all N+1 candidate starts ending at or before that
reading within the preceding N transitions. The probability of false zeros
is at most 1−(N+1)p, where p is the probability of a successful start.
This uses stationarity and requires no inverse for the underlying dynamics.

## A constraint on computation

Use [the clock model](CLOCK_STARTS.md), including its stationarity, fixed
display, measurable events and lack of external resets. Let w = 2e+1,
N ≥ w, L = N+w and D = w−Lp. Read a register R at successful starts.
Propose a fixed deterministic update g of this register after L steps.
Define two probabilities under the original law, before conditioning on success.

* O counts successful starts whose register value has no preimage under g.
* E counts successful starts followed L steps later by another success at
  which the register differs from the proposed output.

Lean proves **O ≤ D + E**. Slide the observation forward by L. Each omitted
value seen at a successful endpoint requires either an unsuccessful earlier
start or an erroneous update. Stationarity preserves O under the shift.
[Clock memory](CLOCK_MEMORY.md) bounds the first contribution by D.

For a finite register, if each symbol occurs at successful starts with mass
strictly greater than D+E, g has to be a permutation. In particular, at full
clock performance and zero errors, positive mass for each symbol suffices.
The strict threshold matters. On m exact blocks of 0 through N followed by one
extra nonzero tick, put m−1 through 0 on successive starts. The saturating
decrement g(r) = max(0,r−1) omits m−1. The extra tick breaks one scheduled
return, giving O = D = 1/(mL+1) and E = 0. The finite checks also attain the
other extreme. Alternate a register bit on a perfect clock and propose a
constant-zero gate. Half the returns disagree, giving O = E = p/2 and D = 0.

## Converse construction

Take a phase in the integers modulo N+1 and a register with any permutation u.
Advance phase by one every step. Apply u exactly on entering phase zero.
Lean checks an explicit inverse, proves that the register holds its value
through ages 0 to N, and computes the return from (0,s) to (0,u(s)).
The successful exact starts coincide with phase zero. On a nonempty finite
register the uniform product law is invariant by bijectivity and gives each
phase mass 1/(N+1) by counting. This last weighting is a paper argument.

The construction realises a specified gate. It does not derive the gate from
the clock, assume arbitrary programs are available, or require that each
hidden degree of freedom repeats. The restriction applies to a closed
deterministic register update sampled in steady state. Fresh inputs, prepared
memory, and a larger state carrying discarded information can change the
description. There is no heat bound here. The underlying order of steps is
still supplied, so the emergence of physical time remains open.

Run atlas/check-clock-gate.sh and python3 -B -m unittest atlas.test_clock_gate.
The inequalities and construction are formal. The sharpness examples above
are counting arguments with finite tests.
