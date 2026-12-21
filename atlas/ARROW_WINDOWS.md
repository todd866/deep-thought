# Recognising direction in a reversible binary register

Suppose a strip of bits arrives with adjacency intact and its two ends
unlabelled. The observer knows a deterministic rule and must identify
which end was read first. A tie includes a palindrome, since the two
physical ends cannot be distinguished from the bits.

For a register holding d ≥ 3 bits, **d+3 readings are necessary and
sufficient in the best design for a worst-case guarantee**. Every
reversible binary shift rule admits an ambiguous record of length d+2.
Some rules stay ambiguous forever. At d = 1 or 2 every such rule does.

## What is assumed

The state is the current d consecutive bits. The register shifts left
one place and appends a bit. By the [window classification](LAG_WINDOW.md),
every invertible update of this kind has the form

    (a, t) ↦ (t, a XOR g(t))

where t contains d−1 bits. Seeing d successive outputs determines the
whole state in the proposed direction. The reverse sequence also names a
possible state. No transition has been checked yet. These are noiseless
support statements and use no sampling distribution.

## A three-bit example

Take g(t) = 1 when t is lexicographically at least its reversal, and zero
otherwise. With d = 3 the first three outputs 000 extend to 000101.
Read backwards, 101000 would have to start with 1011 under this rule.
For a harder case, the five-bit strip 10001 is compatible both ways.

| Readings | 3 | 4 | 5 | 6 |
| --- | ---: | ---: | ---: | ---: |
| Distinct possible records | 8 | 8 | 8 | 8 |
| Compatible both ways | 8 | 4 | 2 | 0 |

## Why three checks suffice

In a valid block a,t,b, reading backwards works exactly when g(t)
equals g(reverse(t)). For the comparison rule this happens precisely
when t is a palindrome. Any injective ranking of the interiors works.

Two checks cannot always suffice. For any rule put d zeros between two
copies of the same bit g(all zeros). Both checks pass in both directions.

Three ambiguous checks would require three consecutive palindromic
interiors of length n = d−1. Number the bits from zero. The first
palindrome gives x₁ = xₙ. The second gives x₃ = xₙ, and the third gives
x₃ = xₙ₊₂. Thus x₁ = xₙ₊₂. But the middle check requires those endpoints
to differ, because the comparison rule flips the bit on a palindrome.
This contradiction works for every n ≥ 2.

## Where direction enters

If the rule is unknown, replace g by the rule t ↦ g(reverse(t)).
That single alternative rule accepts the reversed record at every
length. The proof uses the same mirrored rule across all records.
Thus a calibration of the law can supply the missing asymmetry. The
example assumes ordered neighbours and a bit that is unchanged by
time reversal. Invertibility permits recovering the previous state.
It does not impose symmetry under reversing a record while keeping that
same law and observation convention. No entropy production, physical
duration or cosmological arrow is inferred.

[Lean](ArrowWindows.lean) checks the local criterion, both bounds,
the orbit interpretation, the small registers and the mirrored law.
The table is a finite enumeration. Run atlas/check-arrow-windows.sh
and python3 -B -m unittest atlas.test_arrow_windows.
