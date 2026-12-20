# A smooth change in gain produces a sharp memory threshold

The [paired model](PAIRED_NOISE.md) started with opposite inputs. Here
the input gains start at 1 and 0.98. On each write of bit b, use

    x′ = (x + 2b)/3 + g + a
    y′ = (y + 2(1−2r)b)/3 + g + c
    r′ = r(2−r)

Both signals start at zero, r starts at 0.01, and each local error a,c
has magnitude at most 0.01. Shared additive drift g is arbitrary.
The gain update is exact. The observer knows the number of writes and
has only the final pair of real readings. No reset occurs.

## Exact change in what can be inferred

[GainMemory.lean](GainMemory.lean) proves that for every length from
three through nine, two histories with different last three bits can
produce identical pairs. At nine writes, chronological inputs 111111000
and 000000100 can both end at (0.022, −0.022). From ten writes onward
every pair uniquely determines the latest three bits for every allowed
noise history. This says nothing about recovering the early bits.

The half-difference cancels g. Its update uses input gain r and local
error at most 0.01. Conversely any such error trajectory can be realised
with the two readings opposite, so a collision survives full observation.

After t prior writes the half-difference lies between −0.015 and
r(t−1)+0.015 for positive t. From t = 7 onward, 2r(t) − r(t−1)
exceeds 0.81. This margin lets us infer the latest bit even if two
candidate readings differ by up to 0.24. Undoing a matching bit takes
an uncertainty in the difference between candidates from E to at most
3E + 0.06. Starting at zero, this gives 0.06 then 0.24, enough to
infer three bits. At length ten the third step uses t = 7.

## What changes and what is assumed

The mismatch 1−r squares on each update. Its convergence is built into
the model. Exact symmetry r = 0 would persist. The threshold comes from
the interaction of this prescribed law, old inputs and noise. We have
no derivation of this law from physical oscillators. It is a benchmark
for a future coupling model, with no claim of a physical phase transition.

Run `sh atlas/check-gain-memory.sh` and `sh atlas/check-tests.sh -p test_gain_memory.py`.
