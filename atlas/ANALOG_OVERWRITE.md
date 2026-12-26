# A reversible register that looks as if it forgets

The [finite reversible reader](BLANK_DENSITY.md) cannot reliably overwrite its memory forever on arbitrary stationary inputs. One continuous coordinate changes the answer. The price appears in the precision needed to recover old distinctions.

## Three symbols for the dial

For the [direction detector](DIAL_EVENT.md), encode agreement as 0, disagreement with the first sensor on as 1, and the remaining case as 2. Report using the previous stored symbol and current sensors. Then update x by

    x' = x/4 + (1 + 11i)/32 + z,    |z| ≤ 1/32.

Starting anywhere in [0,1], even adversarial disturbances at every write leave the three possible outputs in [0,10/32], [11/32,21/32] and [22/32,1]. Thresholds at one third and two thirds recover the latest symbol. The previous symbol therefore supports the exact event rule from the second reading onward.

Each undisturbed input selects a bijection of the real line. Its inverse subtracts the offset and multiplies by four. The operating interval maps into a proper subset of itself. This distinction is essential. The reader has infinitely many possible internal states in one dimension. Its three visible labels do not evolve by permutations.

## The sharp tradeoff

Take N ≥ 2 ordered symbols. Require that every prior state in [0,1] can receive any symbol, that the resulting bands stay inside the interval and are strictly ordered even with closed error radius e ≥ 0, and that each ideal write preserves at least a fraction w > 0 of every pairwise distance. Such real-line bijections exist exactly when

    N(w + 2e) < 1.

Each pair of endpoint images needs width at least w. Allow e at both ends of every band and leave strict gaps between neighbours. Conversely use slope w and equally spaced offsets from e to 1−w−e. These hypotheses specify a reusable ordered register. Other memory architectures need their own bounds.

## What becomes of the old information?

Under the same n ideal writes the example shrinks an initial difference by 4⁻ⁿ. Each backward step amplifies uncertainty fourfold. After just two writes, initial values zero and one differ by 1/16. Opposite final disturbances of 1/32 can make them exactly identical while leaving the latest label correct. Unknown disturbances break exact recovery. A finite rounding rule may likewise preserve the visible answer while losing microscopic invertibility.

There is a simple area-preserving extension for each fixed input. Add a conjugate coordinate p and send it to 4p. The product of the two scale factors is one. Any nonzero initial p then escapes every bounded interval under indefinite writing. This example provides a place for compensating expansion. It gives no universal energy cost or proof of a physical implementation.

[Lean](AnalogOverwrite.lean) verifies the ideal inverses, exact threshold, contraction identity and noisy ternary decoding. The two-coordinate extension is on paper. [Tests](test_analog_overwrite.py) check inverse histories, the dial and an exact collision. [Axiom audit](check-analog-overwrite.sh).
