# One coordinate can hide a history

[Repeated overwrite](OVERWRITE.md) requires 2ⁿ distinct states for n
binary writes from a fixed start. How many continuous coordinates does
that force? One suffices if it can carry arbitrarily fine distinctions.

## A reversible command with a contracting forward action

Start at x = 0. On command b in {0,1}, replace x by (x + 2b)/3.
On the whole real line each command is a bijection with inverse
y ↦ 3y − 2b. Forward states stay in [0,1]. Each command maps this
interval into a proper subinterval, so the restricted maps are injective
and fail to be onto. Reversing a command magnifies errors threefold.

The ternary digits after the point are the input bits doubled, newest
first. After commands 1,0,1 the state is 0.202 in base three, or 20/27.
The latest bit is visible by comparing x with 1/2. For a known length
the earlier bits can be recovered by repeatedly undoing that operation.
Length matters because initial zero commands leave the start unchanged.

## Three experiments with different error models

| Task | Guarantee proved in [Lean](ScalarMemory.lean) |
| --- | --- |
| Read the latest bit after exact writes | Any final absolute error below 1/6 is safe. |
| Read each new bit with fresh errors at every write | Each additive error below 1/9 in magnitude keeps the state in [−1/6, 7/6] and the newest bit correct. |
| Recover all n bits after exact writes | A single final error below 3⁻ⁿ permits unique recovery. At equality two histories can coincide in the measurement. |

For the last row take n ≥ 1. Two histories differing only at the first
write and followed by zeros end at 0 and 2/3ⁿ. Their midpoint is
compatible with either. The separation proof shows no closer pair
exists among distinct words of length n. At n = 10 the threshold is
1/59049. There is no comparable loss of tolerance for the newest bit.

## What the example rules out

Exponential growth in the number of states alone cannot establish
high geometric dimension. The cost here appears in resolving old
distinctions. This is a discrete, externally driven mathematical model.
It proves neither physical reversibility nor the availability of infinite
precision in an oscillator. The encoding is the elementary ternary Cantor
construction. The contribution here is the checked comparison of error
models under the same overwrite specification.

Run `sh atlas/check-scalar-memory.sh` for the nine theorems.
Run `sh atlas/check-tests.sh -p test_scalar_memory.py` for exact fraction checks.
