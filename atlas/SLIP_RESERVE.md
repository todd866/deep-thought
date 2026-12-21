# What would make a rare crossing reliable?

Fix the timing layout, direction and source contrast of the
[uniform crossing experiment](SLIP_ODDS.md). A controller prepares the
common downstream phases before the experiment. Its action on phases
and memory together must be a permutation. The goal is to guarantee
the earliest possible phase difference at distance D for every initial
phase assignment.

Let n = D−1. Of the 14^(n+1) assignments, 14 × 8^n are successful.
A permutation of the phases alone preserves this count. Under a uniform
ensemble, no fixed duration of closed reversible evolution on that
space can change the fraction. If the observation time can be selected,
T candidate permutations cover at most T times as many starting states.
Guaranteeing a hit this way requires at least (7/4)^n candidate times.
These statements do not assume the dynamics mixes.

## Exact memory budget

Suppose the controller has M possible memory states and initially admits
A of them, independently of the phases. To guarantee success it must
fit every admissible input into the successful states times all memory.
[SlipReserve.budget](SlipReserve.lean) proves necessity and sufficiency.

    7^n A ≤ 4^n M

For sufficiency, embed those inputs into the target and match the two
finite complements by a bijection. Equivalently, swap failing inputs
with distinct successful states outside the admitted memory set. This
is a global existence result. Neither locality nor speed of preparation
is guaranteed. The Python test implements the swaps at distance three.

For D = 301, a fully initialised register of 243 bits suffices, and 242
cannot guarantee success. This applies separately in each direction.
Starting with every memory state possible removes the advantage,
regardless of the size of the register.

## Why the memory cannot immediately be reused

If all successful outputs must simultaneously leave the register in its
original allowed set, then every phase assignment must already be good
(fixed_memory). For a proper target the controller must allow some
memory states previously excluded, or have some further place to put
the displaced distinctions. The entire action remains reversible.
It can be undone after using the prepared state if the intervening
dynamics allows it. The proof gives no unavoidable heat cost.

This separates deliberate reversible preparation from spontaneous
selection. The counts assume full independent starting support and a
fixed target. Correlated environments, restricted ensembles, changing
targets and observation-dependent stopping require their own accounting.

Run atlas/check-slip-reserve.sh and python3 -B -m unittest atlas/test_slip_reserve.py.
