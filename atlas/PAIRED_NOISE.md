# Two unreliable readings can preserve a reliable history

Consider two simultaneous writes of the same bit b. Both coordinates
start at zero. The shared error g can change at every update. Each
coordinate also has a separate error a or c. Their bounds are
|g| ≤ G and |a|, |c| ≤ E. Read the final pair exactly at a known length.

    x′ = x/3 + 2b/3 + g + a
    y′ = y/3 ± 2b/3 + g + c

Only the sign changes between the two experiments. Both use two real
coordinates, two simultaneous updates and one new bit per tick.

## Exact result

[PairedNoise.lean](PairedNoise.lean) proves an equivalence for every
finite length and every requested suffix. For the [scalar memory
test](SUFFIX_NOISE.md), use the following effective error.

| Encoding | Sufficient statistic | Effective bound |
| --- | --- | --- |
| Identical copies | (x+y)/2 | G+E |
| Opposite signs | (x−y)/2 | E |

In the opposite case the disturbance g disappears from the difference.
The result also bounds every possible decoder of the full pair. Any
admissible scalar trajectory can be lifted to the pair (x,−x) by taking
zero shared error and opposing local errors. Thus ambiguous scalar
histories can produce exactly the same two readings. For identical
copies, split each allowed error between shared and local contributions
and put both coordinates on the diagonal.

For k ≥ 1 recent bits, the effective bound must be at most 3⁻⁽ᵏ⁺¹⁾ to
guarantee recovery across all finite lengths at least k.

## A concrete separation

Take G = 1/3 and E = 1/100. At every length there is a first-coordinate
reading compatible with every possible word, and likewise a second-
coordinate reading. The two masking scenarios can use different noise
sequences. The pair with opposite signs guarantees exactly three recent
bits across all lengths. Identical copies cannot guarantee even one.

For two independent positive streams under the same disturbance model,
the identical-input case alone rules out guaranteed recovery of both
latest bits. They carry two fresh inputs per tick. Opposite encoding
spends that second input opportunity on redundancy. The earlier
[serial bank](BANK_NOISE.md) also has a different update schedule.

This is differential signalling with a matched gain and a common
disturbance. There is no spontaneous synchronisation in these equations.
Adversarial ambiguity of a single reading does not imply zero statistical
information under a particular noise distribution. No biological or
physical implementation is assumed.

Run `sh atlas/check-paired-noise.sh` and `sh atlas/check-tests.sh -p test_paired_noise.py`.
