# Exactly which features survive a timing schedule?

In the [countable bank](ALIGNED_TAIL.md), a history is a sequence of
coefficients in [−1,1]. Its collective velocity signal is

    Y(t) = Σⱼ 5⁻ʲ cⱼ sin(5⁻ʲ t).

Read it at (2π/5)5ⁿ + (n+2)⁻ᵖ with p > 0. Two histories **share a
record** if some single observed sequence has finite total squared
error against both. The numerical error ceiling is unspecified.

[Lean](EchoJets.lean) proves that two histories share a record exactly
when their Taylor coefficients about zero agree at every odd order k
satisfying **2pk ≤ 1**. The infinite observation sequence therefore
distinguishes exactly as much about the history as this finite list.
The comparison is about which pairs can be distinguished in the limit.
It gives no algorithm for reliably estimating the list from finite data.

| Delay exponent p | Orders that must agree |
|---|---|
| 1 | None, all histories share the zero record |
| 1/2 | 1 |
| 1/5 | 1 |
| 1/6 | 1, 3 |
| 1/10 | 1, 3, 5 |
| 1/1000 | 250 odd orders, from 1 through 499 |

## A concrete distinction

Compare a silent bank to one with only c₀ = −1/25 and c₁ = 1 active.
The second signal is −sin(t)/25 + sin(t/5)/5. Its slope at zero vanishes
and its cubic coefficient is 4/625. The pair shares a record for p > 1/6.
At p = 1/6, the squared cubic contribution decays like 1/n and forces
separation. The [fraction tests](test_echo_jets.py) check this example
and analogous pairs through order 15.

## Proof

The [phase return bound](SHRINKING_ECHO.md) lets us replace delayed
samples by samples near zero in either direction, up to square-summable
error. Repeatedly subtract the constant term and divide by the variable,
extending the quotient analytically through zero. In Lean this is
`dslope`. Each resulting function's value at zero is the next Taylor
coefficient. If two signals agree through order k−1 their difference
factors as tᵏ times the difference of the resulting functions.

At the first unequal coefficient the remaining factor stays bounded
away from zero nearby. Conversely, after matching all required coefficients
the remaining factor stays bounded above. The series test for the squared
power t²ᵏ supplies the cutoff, including equality. Odd symmetry removes
all even orders. The more general theorem `finiteJet` works with any
vanishing delays whose even powers first become summable at a given order.

This refines the [full identification criterion](ECHO_CRITERION.md).
The surviving coefficients are real-valued features. Counting them
does not count bits or determine the number of oscillators.

Run `sh atlas/check-echo-jets.sh` and
`sh atlas/check-tests.sh -p test_echo_jets.py`.
