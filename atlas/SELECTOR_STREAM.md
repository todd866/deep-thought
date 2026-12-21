# The record alphabet and the running memory

Use the three-reading model from [record reuse](SELECTOR_REUSE.md).
The same unknown source is independently prepared each run. Equal
priors and zero-one loss give the decision A exactly when its product
likelihood exceeds B's. Every nonempty sequence has a strict winner.

Six labels suffice to encode each run forever. A deterministic accumulator
with M states must fail on some sequence of length 3M, even with that final
length known in advance. This concerns exact decisions on every sequence.
It gives no lower bound on typical error, and a wrong optimal decision is
different from misidentifying the true source.

## A finite witness verified in Lean

Use only readings 001 and 010, with odds 1/2 and 3/2 respectively.
In 3n readings containing k occurrences of 010 the odds are 3ᵏ/2³ⁿ.
The first winning count K satisfies n < K ≤ 2n because 3 < 8 < 9.
Consider two prefixes of length n containing i < j positive readings.
Appending the same 2n readings with K−j positives makes the second
win and the first lose. All n+1 counts require mutually distinct states.
For the restricted input alphabet counting is also sufficient at this cut.

[Lean](SelectorStream.lean) proves the threshold, separation, memory
bound and finite failure witness. The cut bound allows any summary of
the prefix followed by any decoder given the entire suffix. The machine
theorem specialises it to a deterministic state update.

## Exact memory at a known depth with unrestricted future use

On paper the minimum number of distinguishable prefix states after n ≥ 1
runs, supporting every possible continuation length, is

    1 + binomial(n+4, 4).

The five finite odds are 1/2, 3/2, 3/4, 5/4, 7/6. Seeing 000 makes B
impossible forever, contributing one extra state. For the remaining
words let a,b,c,d,e count the five odds in order. The product is

    3^(b+c−e) 5^d 7^e / 2^(a+b+2c+2d+e).

Prime exponents determine d and e, then b+c, then a using the known n,
then c from the power of two. Thus all five-bin histograms are distinct.
Storing one histogram or the absorbing state suffices.

To see necessity take finite odds x < y. A common suffix can realise
3^j/2^k for any k ≥ j ≥ 0. Choose it strictly between 1/y and 1/x.
Indeed log₂ 3 is irrational by unique factorisation. Its positive
multiples modulo one visit every open interval at arbitrarily large
indices. To see this, pigeonhole a finite prefix into narrow equal bins.
A positive index difference gives a nonzero step arbitrarily close to
zero in either direction around the circle. Repeating that step from
any starting index covers the circle to within one step. Apply this to
the logarithm of the desired interval. For sufficiently large j the
integer k placing j log₂ 3 − k inside it satisfies k ≥ j.
The two decisions then differ. Repeated 001 distinguishes any finite
odds from the absorbing state.

| Completed runs | Necessary states | Fixed-width bits |
|---:|---:|---:|
| 1 | 6 | 3 |
| 10 | 1,002 | 10 |
| 100 | 4,598,127 | 23 |
| 1,000 | 42,084,793,752 | 36 |

This is a width at a specified cut. A clock or the count of completed
runs is external to the four independent counters. It is not a claim
about the work needed for exact arithmetic, physical erasure or a
reversible implementation. The absorbing update itself merges states.

[Tests](test_selector_stream.py) enumerate distinct odds through 16 runs,
construct separating suffixes for adjacent finite odds through five,
and check the finite threshold construction through n=50.
Run atlas/check-selector-stream.sh and python3 -B -m unittest atlas.test_selector_stream.
