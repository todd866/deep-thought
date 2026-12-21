# When does relative phase error stay bounded?

[RingCriterion.lean](RingCriterion.lean) gives a necessary and sufficient condition for every real input profile on the nonnegative half of the [reversible rotor chain](RING_ROTOR.md). The chain starts with blank streams, zero speeds and zero angles. The clock is discrete. Angles are unwrapped.

Let A average a site with its right neighbour. For input x, define E(t,i) as t xᵢ minus the actual angle at tick t. Thus E measures tracking error. Differences of E compare how accurately two rotors follow their respective target motions. They allow the target motions themselves to differ.

## Two exact criteria

* Absolute error is uniformly bounded over time and sites exactly when the prefix sums of Ax are uniformly bounded.
* Relative error E(t,a) − E(t,b) is uniformly bounded over all times and pairs exactly when **the sums of Ax over any two equal-length blocks differ by a uniformly bounded amount**, independent of position and length.

For either statement an error bound B gives a spatial bound B, and a spatial bound C gives an error bound 4C. No optimality of the factor four is claimed. The first averaging step matters because the rotor uses the updated speed.

## Proof

The local dynamics give E(t+1) = Ax + A E(t). Summing over the first m sites leaves a boundary contribution of (E(t,m) − E(t,0))/2. If the site errors are bounded by B, this can offset at most B per tick. A larger absolute prefix sum of Ax would force the total error across those m sites past mB over enough ticks.

Conversely set F(i) to minus twice the sum of Ax before i. Direct induction gives E(t) = F − AᵗF. Averaging preserves a uniform bound on F. Applying the argument to the difference of two translated copies of x proves the relative criterion.

## What cancels

Adding a constant c to the input adds exactly tc to E everywhere. Relative errors are unchanged. This is cancellation by comparison. No controller is needed, and the absolute drift is still present.

Local amplitude bounds alone do not suffice. The profile xᵢ = √(i+1) − √i lies in [0,1]. Its first m entries sum to √m, while the next m sum to (√2 − 1)√m. Averaging changes these sums by bounded endpoint terms. The growing discrepancy rules out any uniform relative error bound. This conclusion permits the offending sites to depend on the bound. It does not assert divergence for a fixed pair.

## Verification

Run `sh atlas/check-ring-criterion.sh` for the Lean axiom audit and `python3 -B atlas/check_ring_criterion.py` for 34,944 exact profile/time checks on periodic words of lengths one through six. The finite checks illustrate the recurrence and bounds. The infinite-chain equivalences and counterexample are proved in Lean.
