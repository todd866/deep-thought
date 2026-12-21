# A small register can set a protected collective relation

Take a chain of d ≥ 2 cells with values modulo n. Let C(x) be their
alternating sum, starting with a plus sign. Adding the same amount to
both ends of any link preserves C. Let a register hold a target r.

Change the first cell by r − C(x) and put the old C(x) in the register.
This exchanges the target and the collective value. Doing it twice
restores the entire input. The new relation survives any finite sequence
of link shifts. The operation needs access to the collective value even
though only one cell changes. A [local sweep](RECORD_SWEEP.md) realises the same output law by rearranging the cells.

## Correlation budget

Start the cells independently uniform and the register independent with
distribution q. For any fixed target and any assignment of d−1 output
cells there is exactly one completion satisfying the target, since the
missing coefficient is ±1. Each completed vector has n preimages among
the initial cell vectors, one per displaced value. Thus every proper
subset remains independently uniform even conditional on the target.
The displaced value is uniform and independent of the output cells.

In bits, the joint cell entropy becomes (d−1) log₂ n + H(q).
The total correlation (sum of single-cell entropies minus joint entropy)
therefore increases by exactly **log₂ n − H(q)**. This equals the register's
entropy increase. A fixed bit produces one bit of total correlation at
any order d. A fresh uniformly random target produces zero unconditional
total correlation, even though each conditional relation holds exactly.

This is entropy accounting for a bijection. No heat, work, rate or
equilibration law has been assumed. Reusing a clean register requires
explaining its preparation or recovery. Applying the inverse immediately
also removes the relation. The [budget proof](RecordBudget.lean) verifies the distribution and
entropy argument for any full-modulus counter in this connected model.

## What a noisy register transfers

Let U denote the uniform network law and u the uniform register law.
For independent input U × q, involutivity and `output` give a joint output
P × u with P(x) = n q(C(x)) U(x). The old register content is now encoded
in C. The new register is independent of the entire network. The theorem
`hidden` covers every real observable ignoring at least one cell.

Lean proves D(P ‖ U) = D(q ‖ u) = ln n − H(q) in nats. With at least two
cells, each marginal stays uniform, so the left side is exactly total
correlation. Dividing by ln 2 gives bits. A binary target with probabilities
0.9 and 0.1 supplies about 0.531 bits. A single-cell network would instead
store a local bias.

For flat energy levels and a common thermal scale τ = k_B T, `transfer`
proves F(P) − F(U) = F(q) − F(u) using F = mean energy − τ H.
This is an equality between endpoint distributions. The exchange has
access to C and can change one site conditionally. A local implementation
could spend additional work sensing C, moving signals or resetting memory.
The correlation order can grow at fixed stored free energy. Whether the
work or duration of a local write can stay bounded is a separate question.

Run `atlas/check-record-budget.sh` and
`python3 -B -m unittest atlas/test_record_budget.py` for the axiom audit
and independent noisy-register checks.

## When can the same network count events?

A silent move adds any common residue to both ends of an edge. An event
adds one to any single site in a nonempty allowed set S. We require a
readout from the current configuration that stays fixed on every silent
move and advances by one modulo m on every event. Composition then counts
events relative to the initial reading, regardless of their spacing.

For a finite connected graph the exact criterion is

* m divides n, and
* either m divides two or the graph admits a proper two-colouring with
  all of S in one colour.

Repeating one event n times forces the first condition. A unit increment
at a neighbour must have opposite effect since the paired increment is
silent. Unless +1 and −1 coincide, these signs give the required colouring.
Conversely the signed sum reduced modulo m works, with all signs positive
when m divides two. For a chain of eight-state cells, sources 0 and 2
allow eight phases. Sources 0 and 1 allow only parity because one event
at each is indistinguishable from one silent shift.

The counting rule assumes a direction and a distinction between event
and silent moves. It supplies neither elapsed duration nor an irreversible
arrow. The exchange uses the full modulus m = n.

[Lean](RecordEvents.lean) proves the criterion for arbitrary readouts,
the write, involution and single-link protection. Run
`atlas/check-record-events.sh` and `python3 -B -m unittest atlas/test_record_events.py`.
The tests propagate readings on connected three-site graphs and enumerate
four-cell exchanges for n equal to 2, 3 and 8.
