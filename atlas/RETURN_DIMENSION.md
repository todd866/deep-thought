# Counting hidden directions from a returning signal

Suppose independent perturbations produce two distinguishable response directions at an intermediate observation and seven at a later observation. If all influence passes through the intermediate visible and hidden state, at least five independent directions must be hidden there. This counts state variables, including any omitted environmental memory. It says nothing about extra spatial dimensions.

## What the measurements must mean

At a common baseline a, vary a preparation x. Write v(x) for the measured intermediate state, h(x) for everything else that can carry the perturbation forward, and r(v,h) for a later reading. The maps must be differentiable at the relevant points. A direct later dependence on x would be an additional channel. Rank means rank of a derivative across preparations. One trajectory with seven peaks does not establish rank seven.

The derivative of the later observation factors through the pair (Dv,Dh). Its image has dimension at most rank(Dv) + dim H. This proves the first claim without a reset (rankGain).

A stronger comparison is possible if one can hold the hidden state at its baseline or independently model the visible path. Subtract the response r(v(x),h(a)) from r(v(x),h(x)). The derivative of the difference is D₂r Dh, hence has rank at most dim H (factor, dimension). When Dv vanishes, the unmodified response gives the same derivative (silent).

For a fixed linear step with blocks A,B,C,D and initially zero hidden perturbation, the two-step visible response R is A² + BC. Thus rank(R − A²) bounds hidden dimension from below (twoStep). The rational tests include a full-rank R with no hidden coordinates and an R of zero with a nonzero hidden contribution cancelling A².

## Imperfect measurements and amplification

Assume the final output is in the preparation space. Use consistent norms. Let ε bound the intermediate visible derivative, L bound the later gain from the visible input, and δ bound the error of the full return derivative relative to sign reversal. These bounds must hold in every perturbation direction.

    δ + L ε < 1  implies  dim H ≥ dim X.

If a nonzero input direction left no hidden trace, the visible path could return at most L ε of its size. The observed return requires at least 1 − δ. This proves injectivity of the hidden derivative (nearSilent, robust). A finite hidden space therefore also forces the preparation space to be finite dimensional.

The strict inequality matters. On a single prepared direction, the visible-only step (x,y) ↦ (−ny,x/n) shrinks (1,0) to (0,1/n) and returns (−1,0) on the second step. Here ε = 1/n, L = n and δ = 0. Arbitrarily small visible motion can carry the whole signal. The tests check this boundary with exact fractions. No inference from a detector threshold alone is justified.

## A reversible oscillator attains the bound

Rotate a pair of vectors by angle θ. Starting from (x,0), two successive quarter turns give (0,x) then (−x,0). Observation of the first vector loses all directions at the midpoint and recovers them all later. The second vector has exactly the minimum dimension. The flow composes by addition of angles and reversing the angle undoes it (flow, reverse, dark, returnSignal, sharp).

This extends [binary recovery](RECORD_RECOVERY.md) to a separate smooth model. Angle parametrises change here. No physical clock or biological mechanism is derived.

Run sh atlas/check-return-dimension.sh for [the Lean proofs](ReturnDimension.lean) and python3 -B -m unittest atlas.test_return_dimension for the exact examples.
