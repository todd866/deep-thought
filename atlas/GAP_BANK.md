# When prime powers minimise the cost of reading silent gaps

A single [gap clock](PULSE_GAPS.md) must have at least the smallest odd number of states greater than B. Now allow independent deterministic components, with a known joint start, a common step per move and a full joint reading at each pulse. The task is exact decoding of every finite sequence of gaps of lengths 2d+1 with 0 ≤ d ≤ B. The cost is the **sum of the component state counts**. The archive of readings and the decoder are separate.

Under this cost every minimum bank consists of cycles of prime-power lengths, each with a different prime base. Lengths 1 and 2 never help. The empty bank is allowed for B=0. The components can initially be arbitrary finite deterministic systems. Their pure periodicity follows from optimality.

## Why the arithmetic appears

1. A sequence of immediate pulses reaches any point along the launch orbit. After as many moves as the sum of component sizes, each component is cycling. Let its eventual period be m. If all periods divide 2d for some 1 ≤ d ≤ B, one immediate pulse and one delayed pulse have identical stamps from there.
2. Conversely, modular wheels with those lengths distinguish every pair of gap choices when no such d exists. Subtracting two stamps removes the starting phase. Thus a transient or unused state would permit a strictly cheaper replacement by the eventual cycles. At equality the period fills every component.
3. A length with two different prime factors splits into coprime factors a and b greater than one. Divisibility by ab is precisely simultaneous divisibility by a and b. Coprimality rules out a=b=2, so a+b < ab. Splitting strictly lowers the cost.
4. A period dividing another, including a duplicate, adds no distinction. The remaining periods are powers of distinct primes. This necessary form does not make every such list optimal.

The [Lean file](GapBank.lean) verifies the finite transient bound, necessity and equality condition for component periods, modular separation, prime powers, removal of duplicates and exclusion of repeated bases. The reduction to comparing periods uses the immediate-pulse argument above. This is elementary divisibility and a variant of the classical problem of maximising an LCM at fixed sum. No priority claim is made.

## A four-state component earns its place

Write L for the least common multiple of the periods. The number of distinguishable consecutive gap choices beginning at zero is L/gcd(L,2). A component of length 2 has no effect. A component of length 4 alongside odd cycles doubles the range.

| Components | Sum | Joint configurations | Consecutive gap choices |
|---|---:|---:|---:|
| 3, 5, 7 | 15 | 105 | 105 |
| 3, 5, 11 | 19 | 165 | 165 |
| 3, 4, 5, 7 | 19 | 420 | 210 |
| 211 | 211 | 211 | 211 |

For B between 165 and 209 inclusive, the unique minimum list up to reordering is 3, 4, 5, 7. Gemini suggested this example. [Independent tests](test_gap_bank.py) enumerate all integer partitions through cost 24, compute collisions directly and check the cost-19 claim. The numerical optimum is an exhaustive calculation separate from the Lean results.

## Which assumption does the work?

If cost counts joint configurations, a single 15-cycle ties lengths 3 and 5. For B=209 the single optimal wheel needs 211 configurations while the four-component solution uses 420. The two accounting conventions favour different architectures. Partial sensing, coupling and a single launch followed by reset also change the problem. Neither primality nor independent oscillators have been inferred for nature. Here prime powers follow from independent composition, recurrent use and additive component cost.

Run `atlas/check-gap-bank.sh` and `python3 -B atlas/test_gap_bank.py`.
