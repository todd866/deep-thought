# Which hidden scales control concentration?

An infinite set of hidden fields can leave arbitrarily large gaps in
spatial resolution. This example gives an exact test for when that matters.

## Static model

On ℝ³ let u be a smooth rapidly decaying divergence-free velocity field.
For any subset A of 1,2,4,8,… introduce one vector field vₐ per inverse
length a. Give a simultaneous configuration the quadratic cost

    J = ‖u‖₂² + Σₐ (a ‖u−vₐ‖₂² + a⁻¹ ‖∇vₐ‖₂²).

The visible field and the hidden fields enter local differences and
gradients. The reciprocal weights are a modelling choice. A layer of
thickness 1/a with difference quotient a(u−vₐ) and tangential gradient
∇vₐ gives these weights after multiplying squared magnitudes by thickness.
No duration, chronological update or preferred direction enters J.

**There is a uniform bound ‖u‖₃² ≤ C J for all configurations exactly
when A is unbounded and consecutive scale ratios are bounded.** The
constant may depend on A. For example, powers of two work, and powers
of two with square exponents fail.

## Eliminate the hidden fields

At frequency magnitude r and one real Fourier coordinate the minimum
cost contribution of a layer is W(r,a)u², where

    W(r,a) = a r²/(a²+r²),        v* = a²u/(a²+r²).

The excess is (a²+r²)(v−v*)²/a. Apply separately to real and imaginary
parts. The minimisers preserve divergence freedom. Reflection v ↦ 2v*−v
is an exact energy-preserving involution, leaving u fixed. This proves
a reversible symmetry only. It does not derive an energy transfer law.

Plancherel and nonnegative summation give the minimum multiplier
M(r) = 1 + Σₐ W(r,a). Each W ≤ min(a,r²/a), so summing the dyadic
tails gives M(r) ≤ 1+4r. The series defining J is the budget here.
Minimisers generally do not have finite unweighted Σₐ ‖vₐ‖₂² since
vₐ approaches u. Equivalently use hidden coordinates vₐ/√a, which
are square summable at the minimum. Independent unweighted energy per
copy would change the model.

## Sufficiency and necessity

If consecutive ratios are bounded by B ≥ 1, each r above the first
scale has some a with r/B ≤ a ≤ Br. This gives W ≥ r/(2B).
The mass term covers lower frequencies. Hence J controls the H^{1/2}
norm squared, which controls ‖u‖₃² by [fractional Sobolev embedding,
Proposition 3.4 and Theorem 6.5](https://arxiv.org/abs/1104.4345).
This works for every admissible hidden configuration.

Conversely fix a nonzero real divergence-free Schwartz field φ supported
in Fourier space on 1 ≤ |ξ| ≤ 2. One can take the curl of a fixed vector
times a scalar band-limited bump. Normalise ‖φ‖₂ = 1. The packet
u(x) = r^(3/2) φ(rx) has unit squared mass and ‖u‖₃² = r ‖φ‖₃².

For consecutive L,H take r = √(LH). On this packet all layers at or
below L cost at most 2L in total at the minimum. Those at or above H
cost at most 2(2r)²/H = 8L. Thus J ≤ 11L, forcing H/L ≤
(11C/‖φ‖₃²)² if the proposed bound holds. For finite A, M ≤ 1+Σₐ a
at every frequency and r can grow without limit. Rescale each entire
configuration to J = 1 to obtain the bounded-budget counterexamples.

## What carries over

This strengthens the [hidden energy control](STIFFNESS.md) by testing
coverage rather than counting modes. A finite total tether strength
would fail even with infinitely many layers, since setting every vₐ to
zero would then cost only a constant times ‖u‖₂². The specified weights
and a uniform budget are substantial hypotheses. A physical theory
would have to explain both. No finite-time blow-up claim follows.

[Bath.lean](Bath.lean) checks seven algebraic steps including the
scale-ratio obstruction. [Finite tests](test_bath.py) use rational
arithmetic on all nonempty subsets of ten scales. The Fourier argument
and Sobolev step are on paper.
