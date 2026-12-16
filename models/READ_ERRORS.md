# What can a reader guarantee after one wrong bit?

In the [four-site ring](ARRAY.md) there are 256 possible starts. Sample one second cell at ticks 4, 8, 12, … . One reported bit may be wrong, anywhere. The readout leaves the dynamics untouched.

First read each site three times in succession, in order. At the end of these 12 readings any particular transcript fits **at most three starts**. Yet **no nonconstant yes-or-no question about the start has a guaranteed answer** across all transcripts.

| After those 12 readings | Total readings | Most starts fitting one record | Distinct classes the reader can always identify |
|---|---:|---:|---:|
| Stop | 12 | 3 | 1 |
| Read one preselected site again | 13 | 3 | 2 |
| Read the site that failed its parity test | 13 | 2 | 16 |
| Read that site twice | 14 | 1 | 256 |

The two 13-reading protocols use the same clock, sensor and number of bits. Aiming the last reading at the inconsistency protects the **whole four-bit snapshot at tick 4**. The preselected reading protects the corresponding bit of that snapshot. One more bit enables the reader to use information it already had in the other twelve.

[A physical flip](KICKS.md) changes later cells too. In that experiment the reader gets every final cell exactly. The placement of the stored symbols determines what survives.

## Why three candidates can connect 256 starts

Draw an edge between starts that can produce a common reported record. Any decision that is always correct must agree at both ends of each edge. Agreement propagates along paths. Conversely, a reported record always belongs to a single connected component, so that component is recoverable. This is zero-error recovery over all preparations. It says nothing about the average success of a guess.

For one cycle of n sites with n a power of two, read at ticks n, 2n, … . The [clock change](ReaderClock.lean) puts the initial state in bijection with a pair of bits (a,b) at each site. The simultaneous second-cell readings at that site follow

    a, b, a XOR b, a, b, a XOR b, …

This follows from the reversible recoding at each doubling of the spacing. In these coordinates the wiring is the identity after a full circuit. The coordinates can change independently because the recoding is a bijection. This independence concerns possible preparations, without assuming a probability distribution.

Each pair of distinct local triples differs in exactly two positions. One false report on each of two different starts can therefore give a common record. Changing one site at a time connects every start to every other. [ReaderDecision](ReaderDecision.lean) proves this and the equivalent failure of robust decisions for any saturated noiseless code.

## Exactly which information returns?

A single error in the survey makes one triple have odd parity. If a triple fails, all later reports must be clean. If none fails, the survey was exact and any extra reports can be ignored. At the next tick the sensor reads a, wherever we send it.

- [ReaderFixed](ReaderFixed.lean) proves that with the final site chosen in advance, every guaranteed answer is a function of a at that site. That bit can be recovered.
- [ReaderQuotient](ReaderQuotient.lean) proves that with the site chosen from the received log, every guaranteed answer is a function of the vector of all a bits. That whole vector can be recovered. Two starts differing in just one b have a common noisy survey and agree on every possible next reading. Such pairs connect the whole set with fixed a.
- [ReaderRetry](ReaderRetry.lean) and [ReaderLink](ReaderLink.lean) show that two extra readings at the flagged site give a and b, enough to reconstruct the initial physical state.

These statements fix the first 3n questions. With another initial schedule a reader interested in a single designated bit could repeat that bit three times and take the majority.

## Optimal full recovery

| Protocol on the full-circuit clock | Worst-case budget | Four sites |
|---|---:|---:|
| No errors, fixed route | 2n | 8 |
| One possible error, fixed route | 5n | 20 |
| One possible error, adaptive route | 3n + 2 | 14 |

The optimal adaptive route can move strictly forward between blocks. Check each triple before leaving the site. On the first failure take two more readings immediately, then move on. Later triples now arrive in the cyclic order (a XOR b, a, b). With no failure the last two readings are padding. [ReaderForward](ReaderForward.lean) verifies the decoder. [ReaderPath.sharp](ReaderPath.lean) verifies the order on every branch and the sharp worst-case budget. Both fixed and forward routes visit every site in order and require n−1 changes of position. The model allows each move between samples with no back-action.

**Fixed lower bound.** To tolerate e flips, starts differing only at one site must have Hamming distance at least 2e + 1. Fix one local value and compare it with the other three. Each reading there separates the chosen value from two of the others. Thus 2r ≥ 3(2e + 1) for r readings there. [ReaderDistance](ReaderDistance.lean) proves the bound and the error-ball criterion. [ReaderBlocks](ReaderBlocks.lean) achieves it with 3e + 2 consecutive readings at each site, starting at any phase.

**Adaptive lower bound.** Follow a truthful branch until only two questions remain. Fix every site except one. For each of its four possible letters count the disagreements r with the prefix. A letter at r = 0 still needs three distinct endings, one for truthful replies and one for a lie in each remaining position. At r = 1 it needs one ending. The four available binary endings must accommodate all these possibilities. Each earlier visit contributes two disagreements across the four letters. With at most two visits the required endings total at least five. Thus every site has already received at least three visits. [ReaderTree](ReaderTree.lean) proves this for arbitrary balanced local binary questions, even with free changes of site and phase. The counting method uses [Berlekamp's weight for the one-lie game](https://math.iit.edu/~rellis/papers/9how.pdf#page=2). Here the restriction to local questions supplies the extra bound.

## A different clock gives a different frontier

Return to **every second tick** on four sites. The two recoded sectors each have two sites and 16 possible local starts. For fixed schedules that allow one error, each sector needs at least seven reports. Six bits have room for 64 strings, while sixteen disjoint radius-one balls of length six need 112.

With exactly seven reports the balls fill the space. The distances from the zero word have counts 1, 0, 0, 7, 7, 0, 0, 1 at distances zero through seven. To see this, let Bₖ count codewords of weight k. Counting the weight-k words in the balls gives

    binomial(7,k) = Bₖ + (8−k) Bₖ₋₁ + (k+1) Bₖ₊₁.

Start with B₀ = 1 and zero counts outside 0 through 7. In each sector the three nonzero uniform preparations are three-cycles, each silent on one of the three different phases. Their report weights are seven minus the readings in that phase. The only phase counts summing to seven are therefore 0, 3 and 4, in some order. Both sectors use at least two phases, so some phase must accommodate at least six reports. Fifteen consecutive frames supply just five per phase.

The [finite search](even_routes.py) checks all 31,824 local multisets of seven site and time choices modulo the six-frame period. Exactly 24 pass. Combining two valid designs gives no fit in 15 frames and 16 ordered design pairs that fit in 16 frames. A separate 15-reading route succeeds in 15 frames. Thus **14 readings finish no earlier than tick 32, while 15 suffice by tick 30**. The script emits both routes. [Tests](test_even_routes.py) independently replay all physical starts and verify disjoint one-error balls. The specific stride-two enumeration is outside Lean.

## Replay and limits

```sh
python3 -B models/reader_components.py
python3 -B models/even_routes.py
echo '{"n":4,"state":[1,0,0,1,1,1,0,0],"strategy":"forward","errors":[4]}' | python3 -B models/read_error.py
python3 -B -m unittest models.test_read_error models.test_reader_components models.test_even_routes
```

[read_error.py](read_error.py) advances the physical ring once per tick. States list all first bits followed by all second bits. Error positions are zero-based report indices. The policies are `two`, `five`, `three_plus_two` and `forward`. The simulator alone knows the injected errors. The decoder sees its chosen readings. Exhaustive tests cover all starts and every permitted error position for one, two and four sites.

[reader_components.py](reader_components.py) reconstructs the graph partitions and compares the actual sets of starts to the predicted classes. It does not infer connectivity from counts alone. With two errors the guarantee fails. Flipping reports 0 and 1 of the all-zero start makes the first triple 110, a valid codeword for a different start. State perturbations, clock slips and uncertainty about the wiring require separate models.
