# How many signs can one bounded reading resolve?

After the [first phase readings](PHASE_FEEDBACK.md), consider the case
where every real part is zero. Each phase is +i or −i. All sign patterns
are physically distinct in the model and have the same first record.

Let b and d be positive integers. To recover b × d independent signs using
b more readings in [−1,1], with absolute error at most r on each, the sharp
condition is

    r < 1 / (2^d − 1).

Even arbitrary nonlinear queries chosen from previous noisy answers cannot
improve this guarantee. Fixed linear readings attain it.

## Example with twelve unresolved signs

| Further readings | Signs per reading | Required error bound |
| ---: | ---: | ---: |
| 1 | 12 | r < 1/4095 |
| 2 | 6 | r < 1/63 |
| 3 | 4 | r < 1/15 |
| 4 | 3 | r < 1/7 |
| 6 | 2 | r < 1/3 |
| 12 | 1 | r < 1 |

## Why feedback cannot improve the threshold here

Set q = 2^d − 1. Divide [−1,1] into q equal intervals. At error 1/q,
an adversary can replace every answer with the centre of its interval.
The next query sees that rounded answer. Induction constructs a consistent
rounded transcript even when every query depends on the previous answers.
There are at most q^b such transcripts for (q+1)^b possible inputs.

For achievability, group signs in blocks of d. Read their weighted sum
with weights 1, 2, 4, …, 2^(d−1) divided by q. These weights sum to one.
Distinct levels are separated by at least 2/q. Using the entire output
range slightly improves the earlier denominator 2^d on this family.

The bound concerns deterministic guaranteed recovery with bounded errors.
It does not cover random-noise averages, unbounded outputs, side channels,
or protocols that change the initial real-part measurement.

[Lean](PhasePacking.lean) proves the equivalence in `optimal`, with
`sameFirst`, `distinct` and `realised` linking the signs to the phase bank.
Run `sh atlas/check-phase-packing.sh` and `python3 -B -m unittest atlas.test_phase_packing`.
