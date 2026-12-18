# How often must a memory-limited verifier merge states?

Take the [one-pass mismatch verifier](REVERSIBLE_READ.md) on all B-bit
input words, with fixed threshold 0 ≤ e < B. At most W internal states
are available. The step index and comparison reference are supplied.
Charge a layer once if, for at least one fixed input bit, it sends two
distinct reachable states to the same next state. A collision between
different input bits alone is free. Updates and the schedule are
deterministic. There is no auxiliary storage or extra pass.

For exact matching (e = 0) and W ≥ 2 the **minimum number of charged
layers is floor((B−1)/(W−1))**. A general threshold also admits an
exact optimal schedule. Merge only when the current width has reached W.

## Two constraints

After i readings let k be the mismatch count. Every suffix gives the
same decision for counts below or at a_i = max(0,e−(B−i)), if any are
already guaranteed to pass. Counts above e already fail. More precisely,
clamp k to the interval

    [a_i,b_i] = [max(0,e−(B−i)), min(i,e+1)].

Every two distinct counts a < b inside the interval can be separated
by a suffix with e−a mismatches. Thus at least F_i = b_i−a_i+1 states
are required, and clamping suffices. The maximum is 1+min(e+1,B−e),
attained at i=e+1. Smaller W is infeasible even with unlimited merges.

A free layer must increase reachable width by at least one. For the
transition from i to i+1 fix a remaining suffix with max(0,e−i)
mismatches. The residual test is a nonconstant threshold on the first
i+1 bits. Its accepting preimages under the match and mismatch maps
are strictly nested, so injectivity forces growth as in the reversible
proof. This argument does not require earlier layers to be reversible.

## Attainment and optimality

Start with the singleton interval [0,0]. At each free step keep the
lower endpoint and increase the upper by one. The match leaves the
state index unchanged and the mismatch increments it. Neither can
collide. If width is already W, add the incoming mismatch and clamp
into [a_i,b_i] for the new layer. This remains correct even after earlier
clamps. A previously forced pass or failure stays forced after the next
bit, while an undecided count is still represented exactly. The retained
interval always contains the minimal interval because each endpoint of
the latter advances by zero or one. Every retained integer is reached.
A clamp from W states must be charged by the free-growth constraint.

Compare any feasible schedule to this rule by the pair (charges so far,
current width), ordered lexicographically. Given a tie on charges the
greedy width is no larger. If it must merge, so must a tied competitor.
If a competitor previously paid one more charge and now catches up, the
greedy width after merging equals the minimum F_i. These cases preserve
the order inductively. In the exact-match case F_i = 2 for i ≥ 1.
The first merge is at reading W and later merges are W−1 readings apart,
giving the formula.

[Lean](ReversibleRead.lean) checks the reachable-set growth lemma, suffix
separation and the greedy comparison induction given the two numerical
constraints. The reduction to these constraints and the clamping
implementation are argued above. [Code](merge_read.py) and
[tests](test_merge_read.py) compare all deterministic transitions for
width two through five observations and width three through four, up to
state relabelling, and check every input through length eight for the
constructed schedules.

## Example with 1,779 readings

| States | Exact match | Allow one mismatch | Allow twelve |
|---:|---:|---:|---:|
| 2 | 1,778 | infeasible | infeasible |
| 16 | 118 | 126 | 586 |
| 64 | 28 | 28 | 34 |
| 256 | 6 | 6 | 7 |
| 1,780 | 0 | 0 | 0 |

Entries count layers permitting loss of distinctions among histories.
A single layer can collapse many states, and a particular input might
never use the colliding transitions. Without a probability law, physical
implementation and accounting for side information, this count gives
neither bits erased nor dissipated heat. The clock and fixed schedule
are outside W.

[Information accounting](RESET_LEDGER.md) compares merge frequency with
conditional information loss, including the final reset.
