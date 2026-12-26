# Relative duration from the amount of change

[Flow clock](FLOW_CLOCK.md) assumed equal slots. Here the input is a finite
collection of signed transfers xᵢ with no durations. Give each transfer a
positive share wᵢ of a unit budget. Consider the cost

    C = Σ xᵢ² / wᵢ,     Σ wᵢ = 1,     L = Σ |xᵢ|.

For example, if the budget is a fixed total duration T and each transfer
uses the same resistor R at constant current, heat is (R/T) C. This
extends the earlier discharge law to both signs. It does not include the
earlier write reward. The mathematics needs only the cost functional.

## What the optimum determines

    C − L² = Σ (|xᵢ| − L wᵢ)² / wᵢ.

When all transfers are nonzero, the unique optimum on a nonempty collection
assigns wᵢ = |xᵢ|/L. For an ordered path, accumulated absolute change divided
by total absolute change gives the optimal fraction elapsed. Equal steps
are unnecessary. Splitting a transfer proportionally preserves cost, length
and the readings at all old boundaries. Reversing course adds length compared
with merging the two moves into their net displacement.

With idle segments and positive shares the identity still holds, but if
L > 0 no allocation attains equality while giving an idle segment time.
If every segment is idle, all allocations cost zero.

## A sharp error bound

If C ≤ (1+ε)L², for **every** subset A simultaneously,

    | Σ_A wᵢ − Σ_A |xᵢ| / L | ≤ √ε / 2.

This includes every prefix. The signed discrepancies sum to zero, so
any subset discrepancy costs at least twice its absolute value in total
absolute discrepancy. Applying the same cost identity to those discrepancies
gives the bound. The factor 1/2 cannot be improved even on closed paths.

| Transfer | Budget share | Optimal share |
|---|---:|---:|
| +50 | 5/11 | 50% |
| −5 | 1/22 | 5% |
| −45 | 1/2 | 45% |

At the second boundary 50% of the budget has elapsed and 55% of the
distance has been covered. Cost is 10,100 against a minimum of 10,000.
The Python test checks this with fractions. Lean gives a separate exact
closed witness with transfers (2, −3, 1).

## What remains hidden

Knowing the present value and endpoints need not recover this fraction.
Starting at 0 and ending at 2, the paths (1, 2, −1) and (2, −1, 1) both
have length 4. They visit 1 at fractions 1/4 and 3/4 respectively.
The first visit is on the way up and the second on the way down.

The optimum fixes relative shares even on an unordered collection. Calling
their partial sum elapsed time requires a choice of past events, and knowing
the full length may require future information. No absolute unit, direction,
autonomous optimisation or causal online readout follows from this result.

[Lean](VariationClock.lean) proves the error estimate in squared form.
Run `atlas/check-variation-clock.sh` and `python3 atlas/test_variation_clock.py`.
The latter includes Gemini-assisted rational checks.
