# The memory cost of one tick of timing uncertainty

The [double pulse](JITTER_WIDTH.md) starts at phase 0 or 1, independently on each lap. The reader sees the phase and the memory before each update. The writer sees only silence or signal, each acting by a fixed permutation. All runs share the same prepared initial state. A single decoder must identify the lap at every phase across all allowed schedules.

For a 60-tick clock the exact minimum memory is as follows.

| Laps | Ages to distinguish | Known timing | Uncertain timing |
|---:|---:|---:|---:|
| 2 | 120 | 2 states | 3 states |
| 3 | 180 | 3 states | 5 states |
| 4 | 240 | 4 states | 6 states |

The known-timing column uses a single precisely timed wrap pulse as in [BlindWriter](BLIND_WRITER.md). For the uncertain double pulse, the earlier modular counter used two states per lap. Six states and eight states both fit in three bits.

## The strict bound

Suppose the period p ≥ 3 is divisible by each possible silent cycle length from 1 through the memory size s. For m ≥ 2 laps,

    3s > 4m.

Only phase one and schedules with all previous bursts early are needed for this lower bound. Write U for silence and V for signal. Let x be one of the m distinct lap starts under the all-early schedule. Both Ux and Vx can be reported at phase one. These sets must be disjoint across laps. If g starts have Ux = Vx, this costs 2m−g states.

Those g starts form a set G disjoint from UG. Otherwise one start would experience two successive agreements between U and V, so its double pulse would do exactly what two silent steps do. A fully silent lap is the identity by divisibility. This start would be fixed by the lap permutation. An invertible orbit with distinct starts cannot enter a fixed point. Thus 2g ≤ s.

Together the bounds give 4m ≤ 3s. Equality would make G and UG complementary halves. Since U and V agree on G, both permutations swap the halves. Two signals preserve the half, as does the remaining silent evolution because U raised to p is the identity. Every lap start would stay in the same half, contrary to equality requiring both agreeing and disagreeing starts. This rules out equality.

## A six-state construction

Number states 0 through 5. Silence fixes 0 and cycles 1 → 2 → 3 → 4 → 5 → 1. Signal exchanges 0 with 1, 2 with 3, and 4 with 5. Begin at 1. Each double pulse cancels itself. The 58 silent steps yield successive starts 1, 4, 2, 5. By phase three both possible schedules have reached the same state within each lap. The only remaining decoder checks are the first three phases.

[Lean](BurstPacking.lean) verifies the strict bound, the 60-tick specialisation and the six-state construction across arbitrary early and late choices for four laps. The [tests](test_burst_packing.py) check all sixteen schedules and supply the three-lap witness by exhaustive simulation. The two-lap proof is in [JitterWidth](JitterWidth.lean). Run `atlas/check-burst-packing.sh` and `python3 -B atlas/test_burst_packing.py`. Tightness for arbitrary lap counts is open here.

[Order-sensitive updates](ORDER_COST.md) save two states over any commuting design in a four-lap comparison at period 420.
