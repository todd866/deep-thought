# The extra memory needed to tell time

Keep the [evidence register](SELECTOR_AGE.md) unchanged. A decoder sees
this register and one additional tag. It must report the number of input
updates with worst-case integer error at most e through horizon N. Put
H = floor(N/2). The following costs count the possible tag states only.

| Requirement | States |
|---|---:|
| Compress a completed history with error e | floor(H/(2e+1)) + 1 exactly |
| Maintain a reversible tag online with error e | at least max(1,H+1−2e) |
| Maintain an exact reversible clock | H+1 exactly |

For N = 200, e = 5 the finished record needs ten labels. A reversible
online tag needs [exactly 96 states](SELECTOR_LIMIT.md). A 101-state
phase achieves zero error. The general lower bound above is weaker.
These are counts of distinguishable states, not energy or entropy bounds.

## What is supplied to each encoder?

The offline encoder has the history, including its length. In the
online model a tag updates by permutations conditional on the current
evidence and input. No independent elapsed-time counter is provided.
Only the tag and evidence survive. The formal lower bound needs even
less. On histories made of short blocks 011 and long blocks 001,010,
the two block updates must be permutations of the tag common to all
histories at that block depth. These permutations can change with depth.
Input-by-input permutations controlled by the current evidence satisfy
this since every block path has the same evidence at each boundary.

## Why the costs differ

After H blocks, all ages H through 2H have identical evidence. One
estimate can cover at most 2e+1 consecutive ages. For the matching
offline construction the register gives a lower age bound L = ceil(ticks/2).
The true age is between L and L+H. Store its offset divided into bins of
width 2e+1 and decode at the midpoint.

For online updates let w be the number of reachable tags after n blocks.
Each reachable tag has a path of length at least 2n+1−w. This follows by
induction. Every tag in the long-update image inherits two extra steps.
Any other tag requires the reachable set to grow by at least one, since
the long update preserves its size. That pays for the missing step.
In particular the tag reached by n short blocks is shared with a long
path. At n=H the decoder must cover their difference, giving the bound.

For zero error, advance a cyclic phase modulo H+1 once per input.
The interval [L,L+H] contains exactly one representative of each phase.
The decoder returns L plus the modular difference between the phase
and L. The phase wraps, yet the pair determines age from a known start.
This concerns update count in the model and assumes no physical duration
per update.

[Lean](SelectorClock.lean) proves the offline optimum, the online
lower bound and the cyclic construction. [Tests](test_selector_clock.py)
enumerate decoder cases and all pairs of permutation schedules for
one to three states at selected depths. Run atlas/check-selector-clock.sh
and python3 -B -m unittest atlas.test_selector_clock.
