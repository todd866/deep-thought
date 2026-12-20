# How long does it take to detect a moving pulse?

A pulse starts at one of N known sites and shifts one site right between
readings, as in [the Hilbert shift](MOMENT_SHIFT.md). Its amplitude is
−1, 0 or +1. Zero means silence. The observer must report the amplitude.
It need never identify the site.

Each reading takes an inner product with nonnegative weights of squared
sum at most one. Each answer may have arbitrary additive error up to ε
in absolute value. A deterministic observer can choose the next weights
from all previous noisy replies. We count readings, allowing simultaneous
access to many sites and assuming known motion.

For ε > 0 let k be the greatest nonnegative integer satisfying

    k (2ε)² < 1.

Exactly d readings suffice in the sense of a worst-case budget if and
only if N ≤ d k. At ε ≥ 1/2 even one site is impossible. At zero noise
one reading with strictly positive weights suffices for any finite set.

## Why adaptivity cannot improve this bound

Imagine every answer is +ε. Silence permits this transcript. So does a
positive pulse at any site whose moving position never gets weight
strictly above 2ε along this very transcript. This fixes a single sequence
of queries that must cover all possible starting sites. Each query covers
at most k by its squared norm budget. Nonnegativity and the silence option
are essential to this argument.

Conversely split the starting sites into d groups of at most k. At step j
shift the corresponding group by j and give each site the same weight
slightly above 2ε. The strict inequality lets the norm fit. An answer
above +ε establishes a positive pulse. A reading below −ε establishes
a negative pulse. All other transcripts compatible with the model imply
silence. These weights can be fixed before the first observation.

## Why 42 appears

With 1,000 candidate sites and ε = 0.1, each reading covers 24 sites.
At 25 the equal weight is 0.2, allowing exactly the same 0.1 reading
under silence and a positive pulse. Thus 41 readings cover at most 984
sites and 42 suffice. The number depends on the chosen parameters.

[MomentSearch.lean](MomentSearch.lean) proves both bounds and the numerical
instance. Run `sh atlas/check-moment-search.sh` to check the axiom report.
