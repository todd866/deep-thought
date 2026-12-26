# What must a timer remember while its sensor is off?

Replace the externally timed [sparse schedule](ARROW_SPARSE.md) by a finite
reversible timer. It advances once per source update and opens a sensor on
a fixed set S of phases. Its active cycle has q phases. Initial phase can
be arbitrary. It has no reset, external tick counter or input feedback.

Require that **for every delay**, the gate exposes two aligned blocks of
k consecutive bits at that delay within one cycle of possible start times.
For 1 ≤ k ≤ q the long-run read fraction ρ satisfies

    q ρ² ≥ k.

There are explicit timers with q = m²k and ρ = (2m−1)/m², within a factor
of two of the minimum fraction at that size. Thus reducing the read fraction
by half multiplies the lower bound on timer states by four, equivalent to
two more bits of phase capacity. This concerns the timer alone. It excludes
storage for the recorded values, comparison logic and termination.

## Why phase pairs are a limited resource

For each residue d modulo q, the aligned blocks supply k distinct pairs
(x,x+d) in S × S. Their first coordinates are distinct since k ≤ q.
Pairs for different d cannot coincide. Thus |S|² ≥ qk. Excluding the
diagonal gives the refinement |S|(|S|−1) ≥ (q−1)k.

An arbitrary reversible finite timer with autonomous update is a permutation.
Apply the bound to the cycle containing its initial state. Additional
unvisited states cannot improve the duty fraction.

## A reversible implementation

Choose integers m,k ≥ 1, stride B = mk and q = mB. Increment phase modulo q.
Open the gate throughout the first B phases and at the first k phases of
every stride. That costs B+(m−1)k open phases. Equivalently open when

    phase < B+k−1  or  phase mod B < k.

The extra k−1 positions in the first inequality already belong to the next
burst if m > 1. For delay d, choose x in [0,B) with x+d divisible by B.
The k positions from x are open, even if they spill into the next burst.
The positions from x+d are at a burst start. Reduction modulo q preserves
the stride residue. From any initial phase the next x occurs within q ticks.

## Detecting an unknown loop

For P ≥ 1 take k = 12(ceil(log₂ P)+11). Over P+q+k positions compare one
such pair for each delay 1 through P. Choose the first scheduled match of
positions independently of bit values. The timer may mark phase zero in
the record, or the reader can use phase labels and their order to locate
pairs. This requires no observation of the source during closed ticks.
Assume timer origin independent of the source. As in the sparse argument,
even overlapping comparisons prescribe the second block given the preceding
bits. The fair source passes any one equality with probability at most
2^(1−k/12). The union bound is at most 1/1024. Every actual loop passes
its own comparison.

For P = 2¹⁰⁰ and k = 1332, a 1% duty ceiling requires at least 13,320,000
phase states (24 bits) under the aligned-block requirement. With m = 200,
53,280,000 states (26 bits) give 531,468 reads per cycle, or 0.9975%.
This is the fraction over a cycle, not an exact fraction in every prefix.

## What survives for other tests?

Suppose a fixed periodic gate reads for P+q+k positions, P ≥ 3q+k, and
the detector must never reject an arbitrary loop of period at most P.
Even to reject one transcript, S−S must cover every residue. Otherwise
choose d in [P−q+1,P] in a missing residue. No two readings are d apart,
and 2d exceeds the observation span. Every observed bit then occupies
a distinct residue modulo d. Fill the remaining positions arbitrarily to
obtain a consistent loop. This proves qρ² ≥ 1 without the block requirement.
The stronger factor k has not been established for unrestricted tests.

The timer tracks relative phase because a common update advances both
systems. The construction does not explain the origin of that synchrony
or imply that internal changes are thermodynamically free.

[Lean](ArrowTimer.lean) checks offset existence, gate coverage, the pair
injection and size arithmetic. [Audit](check-arrow-timer.sh). [Tests](test_arrow_timer.py)
check rotations, all masks through twelve phases, missing residues and
the example. Detection probabilities and general timer interpretation
are paper arguments.

[Reversible synchronisation](LOCK_DURATION.md) prices the hidden memory needed to capture an unknown relative phase and hold it for a prescribed duration.
