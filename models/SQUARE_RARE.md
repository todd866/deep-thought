# One extra win in 720 without feedback

The [8/9 ceiling for signed parity replies](SQUARE_AFFINE.md) fails for nonlinear replies. In the four-pair model with perfectly positive sign product, Alice and Bob can win **641/720** with simultaneous block measurements. This is exactly Alice's best response to the Bob plan below. The unrestricted optimum remains open.

The example uses the [exceptional report](SQUARE_TILT.md) consisting of one sign and total parity. Bob merges three of its four possible values before answering. This shows that a classical simulation of the full report for every simultaneous measurement plan is impossible. Such a simulation would survive local merging. It remains possible for the unmerged parity replies to score at most 8/9 in the specified game.

## A complete plan

Use the [four-cell embedding](REPLAN.md). Rows and columns 0 and 1 require the product of Alice and Bob's binary signs to equal (−1)^(row × column). The five remaining cells win surely. Draw four signs uniformly with product +1 and supply the corresponding [quarter-turn pairs](SQUARE_CONJUGATE.md). No sign labels are supplied. Alice has blocks 12 and 34. Put Z=Z₁, U=Y₁Y₂, V=Y₃Y₄ and P=UV.

* Bob, column 0, measures (3Z+4X)/5 on his first qubit and X on the others. Return −1 only when the first reading and the product of all four readings are both −1.
* Bob, column 1, measures X everywhere and returns the product.
* Alice, row 0, measures U and V separately and returns their product.
* Alice, row 1, measures V and independently performs a three-outcome measurement on block 12. Its effects are

$$E_0=7(I+Z)/32,\qquad E_r=(25I-7Z+24rU)/64,\quad r=±1.$$

Return +1 on outcome 0. Otherwise return −r times the V reading. Neither measurement setting depends on a reading. Every outcome counts. The effects sum to identity and are positive by anticommutation and 7²+24²=25².

The four contested cells have win probabilities 7/10, 1, 7/16 and 7/8 in row order. Thus (5+7/10+1+7/16+7/8)/9 = 641/720. The plan deliberately accepts less than half at one setting.

## Why the improvement is possible

For first sign a and product b, Bob's nonlinear sign is (1+a+b−ab)/2. The last term reads the other three X outcomes, which have zero correlation with every Alice observable in this state. By the [density expansion](SQUARE_CONJUGATE.md) Bob's two signs therefore act on Alice's side in normalized trace as

$$B₀=I/2+3Z/10+2P/5,\qquad B₁=P.$$

Alice uses A₀=P and A₁=7(I+Z)/32−3P/4. Her CHSH sum is 7/5+5/8=81/40. When the sign product has mean c and all nonempty proper moments vanish, the same plan gives 7/40+37c/20. The fixed plan beats 8/9 exactly for c>73/74. This is a theoretical control, with no claim about measured hardware performance.

## Alice's exact best response

The [rounding argument](SQUARE_CONJUGATE.md#exact-best-response) reduces arbitrary legal Alice replies to two binary decisions. Condition on any shared coins. For each block sample its measurement effect with probability proportional to trace. These draws are independent because Alice's state is maximally mixed. For the first effect let z,u be the expectations of Z,U in the trace-normalized effect. For the second let v be the corresponding V expectation. Then z²+u² ≤ 1 by anticommutation and each coordinate has mean zero.

The best binary processing against B₀±B₁ gives the average absolute value of 1/2+3z/10+k u v with k=7/5 or −3/5. For fixed first effect, the chord between v=±1 bounds the average by

$$\max(1/2+3z/10, |k|\sqrt{1-z²}).$$

For the first row this is at most 7/5. For the second, both branches lie below 5/8+7z/40. The line meets the increasing branch at z=1. Its square exceeds 9(1−z²)/25 by (25z+7)²/1600. Since the mean of z vanishes the second row contributes at most 5/8. The given effects place z precisely at the two contacts, 1 and −7/25.

If the first block is restricted to a projective qubit reading in each computational parity sector, the two directions are opposite and equiprobable. Condition on the sector, keeping both block measurements simultaneous. Averaging the bound over ±z gives at most 3/5 for the second row. When different branches win, the average is at most 1/4+√45/20 < 3/5 by Cauchy–Schwarz. The cases with the same branch give at most 1/2 or 3/5. The constant measurement case has zero transverse coefficient and gives 1/2. Thus this restricted first block cannot beat 8/9 against the same Bob.

With timely feedback, Alice reads V first and rotates the U coefficient by its sign. This attains the unrestricted trace-norm bound for each row, giving CHSH sum (√205+√45)/10. Indeed the two eigenvalues of each effective operator are 1/2 ± √(9/100+k²), of opposite signs. The timing advantage against this Bob survives the nonlinear improvement.

[Direct rational calculation](square_rare.py) and [tests](test_square_rare.py) check the state average, effect normalization, all 320 raw outcome combinations across the contested settings, both marginals, the score and the noise threshold. The optimization argument is written mathematics.

[Optimizing Bob’s tilt](SQUARE_RARE_ANGLE.md) gives a slightly larger advantage and a sharp correlation threshold for this reply rule.

[Lean](SquareRare.lean) checks the grouped outcome weights, the four contested win counts, the 641/720 score and the integer tangent bound. The reduction of the quantum state to these weights and the operator optimization remain written arguments.
