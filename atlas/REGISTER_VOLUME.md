# A bounded reversible register and the price of indefinite operation

The [analogue register](ANALOG_OVERWRITE.md) shrinks earlier distinctions by four on each write. Can a closed system compensate for that contraction without sending a coordinate to infinity?

## Two bounded coordinates suffice

Let fᵢ(x) = (1+11i)/32 + x/4 for i = 0, 1, 2. Inside the unit square use the following autonomous rule.

* If y lies in one of the three disjoint bands fᵢ([0,1]), write y = fᵢ(t). Send (x,y) to (fᵢ(x),t).
* In the gaps swap x and y.

The inverse is the same rule with the coordinates exchanged before and after. Each horizontal input strip maps onto a vertical strip of equal area. The scales 1/4 and 4 cancel. The gap swap covers the complement. This is a piecewise area-preserving variant of the baker map. It consumes the next symbol from y while storing it in x. The future symbols are encoded in the initial condition. The gap branch keeps the dynamics reversible but interrupts consecutive ideal writing.

## How many starts keep writing?

For uniform area the fraction completing n successive ideal writes is exactly (3/4)ⁿ. The permitted initial y values form 3ⁿ disjoint intervals of width 4⁻ⁿ. The fraction drops below one in a million by write 49. This concerns an uninterrupted run from the start. A gap can be followed by further writes.

There is a more general constraint. In any system, regardless of hidden dimension or feedback, suppose at update n every interval of width 4⁻ʲ in the observed x coordinate carries probability at most D rʲ. Every n-write history ends in one of 3ⁿ intervals of width 4⁻ⁿ. Thus

    Pr(n consecutive ideal writes from the start) ≤ D (3r)ⁿ.

If the same constants work at every update and r < 1/3, perpetual operation has probability zero. A uniformly bounded marginal density gives r = 1/4. No independence between symbols is needed. The argument is for exact writes. Bounded noise can preserve the newest symbol while changing the set of reachable histories.

## The boundary is attainable

Choose a two-sided sequence of independent uniform ternary symbols. Encode the past in x, newest first, and the future in y, next first, by nested applications of the fᵢ. The nested intervals shrink to single points. The machine advances the split by one symbol. The resulting distribution is stationary and writes forever with probability one. Every level-j interval carries mass 3⁻ʲ and an arbitrary interval of width 4⁻ʲ can meet at most two such intervals. This gives D = 2 and r = 1/3.

So the same reversible dynamics permit perpetual writing with probability zero under uniform area and probability one under a structured stationary law. The latter concentrates the observed coordinate on a Cantor set. Explaining how such preparation could arise is a separate question. No thermodynamic cost follows from the area fraction alone.

[Lean](RegisterVolume.lean) checks the bound, zero-probability implication, inverse construction, transfer and boundedness. Area preservation and the stationary boundary example are paper arguments. [Tests](test_register_volume.py) check the inverse on a grid, exact interval lengths through seven writes and a perpetual two-cycle. [Axiom audit](check-register-volume.sh).
