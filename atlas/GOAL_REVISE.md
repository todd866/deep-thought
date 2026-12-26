# How much memory does it take to change your mind?

Imagine a machine with a single visible bit. It can reset that bit to
zero or flip it. The machinery underneath must be reversible for each
command. How much room does it need to keep giving the right answers?

| Commands available | Internal states for H steps | H = 10 | H = 100 |
|---|---:|---:|---:|
| Flip | 2 | 2 | 2 |
| Reset to zero | H + 2 | 12 | 102 |
| Reset to zero or flip | F(H + 3) | 233 | 1,500,520,536,206,896,083,277 |
| Reset to either value | 2^(H + 1) | 2,048 | 2,535,301,200,456,458,802,993,406,410,752 |

These are exact minima for the task below. The third row at 100 steps
takes **71 bits** to index. Exponentially many states still fit in a
linear number of bits. The counts include the visible bit, exclude the
source of commands and say nothing by themselves about heat.

A flip alone loses no information. Its importance here is that it can
bring the machine back to a situation where another reset has to hide
a distinction. The ability to return changes the price of forgetting.

## What we count

Take finite nonempty sets of visible labels A and commands U. Each
command u specifies a function fᵤ on A. Each starting label has one
designated preparation. A fixed readout must give that label initially
and follow the requested changes after **every prefix of every command
word** through length H. Each command always uses the same permutation
of the internal state space. Reversing an update requires knowing the
command. The machine can be designed for H. There is no outside timer.

Write c₀(y) = 1. The smallest number of internal states is

    c_{h+1}(y) = max(1, max over u of sum of c_h(x) over x with f_u(x) = y)
    N_H        = sum over y of c_H(y).

For reset and flip, the two capacities evolve as (a,b) ↦ (a+b,a).
Starting at (1,1) gives totals 2, 3, 5, 8, 13, …, or F(H+3) with
F(0)=0 and F(1)=1. The [one-command theorem](GOAL_HOLD.md) and
[arbitrary overwrite](OVERWRITE.md) are useful comparisons.

### Why a smaller machine fails

Call a state ready for k if every continuation of up to k commands
works from it. When h+k ≤ H, at least c_h(y) states showing y are
ready for k. Induct on h. The preparations supply one per label.
For the step, fix u and take states ready for k+1 at the predecessor
labels x. Different labels give disjoint sets. Injectivity for u keeps
all these states distinct after the step. They now show y and are
ready for k. This proves the sum for each u and hence the maximum.
There is no assumption that different histories always stay distinct.
Set k=0 and h=H, then sum over labels.

### Why the maximum suffices

Give y a bank of c_H(y) slots. At depth h allow the first c_h(y).
These prefixes are nested by monotonicity. Start in slot zero of the
appropriate bank. For each command separately, order the slots by
the first depth at which they are allowed, breaking ties consistently.
For each slot first allowed before H, assign the next unused slot in
its target bank. Through depth h < H the number assigned to y is at
most c_{h+1}(y), so every prescribed move stays in the next prefix.
Pair the unused sources and destinations arbitrarily to complete a
permutation. Induction gives every required readout. Different inputs
can use the same destination because their permutations are separate.

## What makes the cost exponential?

Draw x → fᵤ(x) for all commands in **one graph**. Group labels into
strongly connected components, so any two members can reach each other
by finite words. The words can use different commands.

Suppose one command merges two distinct members of a component into
another member y (possibly one of those two). Choose return paths from
y to the two sources of lengths l and m. A path transports capacity
without loss. By monotonicity both sources have at least c_h(y) slots
by depth h+max(l,m). The merge gives

    c_{h+1+max(l,m)}(y) ≥ 2 c_h(y).

This conclusion uses a single input for the merge. Two permutations
could jointly give y many incoming edges without ever driving the cost
above |A|. Since N_{h+1} ≤ |A| + |U| N_h, the growth with a returning
merge is exponential. Lean checks the doubling and iterated lower bounds.

### Converse and exact polynomial degree (paper proof)

Assume no such merge exists. Order the components from upstream to
downstream. For each edge from x in D to y in a different component C
under command u, set b=1 if some z in C also satisfies fᵤ(z)=y.
Otherwise set b=0. Define

    d(C) = max({0} ∪ {d(D)+b for all such incoming edges}).

Then every y in C has c_h(y) of order (h+1)^d(C), up to positive
constant factors. The total has the largest of these degrees.

**Upper bound.** Induct on components. Put d=d(C) and let M(h) be the
maximum capacity on C. Each predecessor sum uses one command and
contains at most one internal term. Sums with only external terms are
bounded by K(h+1)^d by induction and finiteness. If d=0, no external
term can occur alongside an internal term, since such an edge would
give d≥1. Thus M(h+1) ≤ max(1,K,M(h)), which is bounded. For d≥1,
a sum containing an internal term is at most M(h)+K(h+1)^(d−1).
Choose K≥1 large enough for both bounds. Starting at M(0)=1, the
inequality (h+2)^d ≥ (h+1)^d + (h+1)^(d−1) gives M(h) ≤ K(h+1)^d.

**Lower bound.** Degree zero follows from positivity. For positive
degree choose an edge realising d(C). The recurrence dominates its
command's sum even if another command attains a larger one. When b=0,
transport from x already gives order at least (h+1)^d at y. When b=1,
fix a path of length L from y to z. Transport, monotonicity and the
common command give

    c_{h+L+1}(y) ≥ c_h(y) + c_h(x).

Here x has degree d−1 by induction. Sum along multiples of L+1 to
obtain growth at least of order (h+1)^d, then use monotonicity between
multiples. Paths of fixed length from y carry the bound to every member.

Every positive integer degree k occurs. On labels 0,…,k let command i
move i−1 to i and leave all other labels fixed, for 1 ≤ i ≤ k.
Capacity at 0 stays one. At i ≥ 1 each step adds the previous capacity
at i−1 to that at i. Pascal's identity gives

    c_h(i) = ∑_{j=0}^i binom(h,j)
    N_h    = ∑_{j=0}^k (k+1−j) binom(h,j).

Add a command returning k to 0 while fixing the other labels and the
whole ladder becomes one component. The very first merge now has
return paths and growth becomes exponential.

## What could an observer infer about agency?

A reversible two-state flip repeats forever. Reversibility alone does
not force unbounded complexity. The opposite inference fails here too.
Even an unbounded, reversible system can be completely deterministic.

Use two bi-infinite binary tapes. The first contains any prescribed
sequence of commands. The second starts with the visible bit at the
head and zeroes ahead. At each step read the first tape and advance it.
For a flip, complement the current data bit. For a reset, advance the
data tape onto a fresh zero, leaving the old value behind. To reverse,
back up the command tape, recover the command and undo the data move.
This is a single permutation on pairs of tapes. No outside instructions
are needed during the run.

One machine follows **every** prescribed programme for all finite
times, with a different initial tape for each programme. The initial
tape can even supply a sequence with no finite algorithmic description.
Its complexity was supplied at preparation. The machine has no say
over what it will be asked to do.

The observable record therefore cannot by itself decide whether these
revisions were chosen. A sharper question about control is whether
the system can revise the rule by which it selects goals in response
to consequences it experiences. That still leaves open the metaphysical
question of different futures from exactly the same complete state.

## Verification

[Lean proof](GoalRevise.lean) and [axiom audit](check-goal-revise.sh).
The exact minimum, Fibonacci law, returning-merge lower bound and
autonomous replay are formalised. The polynomial converse and ladder
formula above are paper arguments. The [simulator](goal_revise.py)
implements the construction and a graph classifier. [Tests](test_goal_revise.py)
exercise every ordered pair of maps on one to three labels through
horizons zero to three, every starting label and every input word in
range, plus selected larger cases. No priority claim.

[Reading fresh feedback](FEEDBACK_CREDIT.md) puts a sharp limit on
imperfect tracking and shows how a paired intervention can reveal a
response hidden from every single snapshot.
