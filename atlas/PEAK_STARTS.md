# How often is a reversible detector ready without a reset?

A [peak detector](PEAK_MEMORY.md) counts only new highs in a walk that can retreat one step below its previous maximum. A ready state assumes a peak now. It must answer whether the next advance would register a new high after **every** legal prefix of length 0 through N. A retreat always emits zero. We require each input separately to permute internal memory. Neither update receives fresh storage.

**Under a uniform start on any finite store, the fraction of ready states is at most 1/F(N+2), and the bound is attained.** F(0)=0 and F(1)=1.

| Prefix horizon N | Minimum states | Maximum ready fraction |
|---:|---:|---:|
| 0 | 1 | 1 |
| 1 | 2 | 1/2 |
| 5 | 13 | 1/13 |
| 10 | 144 | 1/144 |
| 20 | 17,711 | 1/17,711 |

[Clock Starts](CLOCK_STARTS.md) asks about one autonomous trajectory and a fixed age display. Here readiness promises correctness across branching future inputs. The exponential penalty comes from that stronger promise and reversible storage. Neither theorem replaces the other.

## Why more memory cannot buy a larger ready fraction

Take all ready starts together. At depth n collect the sets P and D of states reachable at a peak and a dip respectively. They must be disjoint even across different starting states because they require opposite answers on the same next input. Advancement sends their union bijectively onto the next peak set. Retreat sends P bijectively onto the next dip set. Consequently their sizes evolve as (p,d) ↦ (p+d,p). Starting from (r,0) for r ready states, the combined size after N inputs is exactly r F(N+2). It has to fit inside the machine.

The same calculation works with probability mass when those disjoint unions are additive and each indicated image preserves mass. The Lean theorem `mass` states the identity directly for set functions under those local hypotheses. A distribution invariant under both permutations suffices. Sampling a single trajectory can fail dramatically. In the construction below, repeated advances leave the ready start 0 fixed. A point mass there is invariant under advance alone and has readiness one. No universal waiting time follows.

## A finite machine achieving the bound

Start at zero. Temporarily let an advance map x to 2x and a retreat map x to 2x+1. Even states indicate a peak. These infinite maps are injections. The advance fixes zero, so a short history can be padded with leading advances. Every state reached through depth N therefore already occurs at depth N.

Keep precisely that finite layer. For each input preserve every transition whose endpoints both belong to the layer. Each partial injection extends to a permutation by matching unused sources to unused destinations. This preserves all required observations. The resulting F(N+2) states include a ready state, and the packing bound rules out a second one. Gemini independently reviewed the nesting argument. The final query reads a flag. We give no guarantee for the state after processing another input beyond the horizon.

## Verification

* [PeakCapacity.lean](PeakCapacity.lean) proves permutation completion, nesting, finite simulation, exact binary detection, attainment and minimality. Run `atlas/check-peak-capacity.sh`.
* [PeakStarts.lean](PeakStarts.lean) proves the two set updates, separation across starts, the mass identity, finite packing and sharpness. Run `atlas/check-peak-starts.sh`.
* [Independent tests](test_peak_starts.py) compute readiness backwards. They check the construction through N=20, all pairs of permutations and all flags on one through four states for N=0 through 3, and failure of advance-only invariance. Run `python3 -B atlas/test_peak_starts.py`.
