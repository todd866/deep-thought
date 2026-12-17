# A three-outcome measurement on both sides

Keep the [four-cell game](SQUARE_RARE.md) with four quarter-turn pairs, full sign moment c in [0,1] and all nonempty proper moments zero. Alice measures blocks 12 and 34 simultaneously. Bob measures site 1 and reads X on sites 2,3,4 simultaneously. For both contested columns he may now choose **any real finite-outcome measurement on site 1** and any binary processing of all readings. Alice may use arbitrary finite-outcome block measurements and arbitrary processing. Shared randomness is independent of the questions. The four-cell embedding fixes how the two binary answers enter the legal replies.

At c=1 the optimal win probability in this family is **0.8913936095486**. The optimal transverse amplitude is (√5−1)/2. It comes from a quadratic stationarity condition in this particular menu. The critical sign moment for beating 8/9 lies between 0.975628233247 and 0.975628233248. The [earlier single tilt](SQUARE_RARE_ANGLE.md) required more than 0.98617. Neither calculation bounds unrestricted magic-square play.

## Implement the plan

On Alice's first block put Z=Z₁ and U=Y₁Y₂, with V=Y₃Y₄ on the other block. On Bob's first site put Z=Z₁ and U=X₁, with V the product of his other three X readings. In either case write P=UV. For 0 ≤ t ≤ 1 put p(t)=(1−t²)/2. On question zero measure V and independently use these three effects with p=p(t) on the first block or site.

$$p(I+Z),\qquad [(1-p)I-pZ±tU]/2.$$

They are positive and sum to identity by (1−p)²=p²+t². On the first outcome return +1. Otherwise Alice multiplies the effect sign by V, and Bob negates that product. On question one Alice returns −P and Bob returns P, each measured by separate factors. In the coordinates I,Z,P the four observables are

$$A_0=(p,p,t),\quad A_1=(0,0,-1),\quad B_0=(p,p,-t),\quad B_1=(0,0,1).$$

The [state expansion](SQUARE_CONJUGATE.md) pairs matching coordinates with weights 1,1,c. Bob's real effects exclude a Y component on site 1. His other sites use only X, so no other Alice components contribute. The CHSH sum is

$$S(t,c)=2p(t)^2+c(1+2t-t²).$$

The win probability is (14+S)/18. For example t=3/5 and c=1 give exactly 5014/5625. All outcomes are retained.

## Why these measurements suffice for the optimum

The relevant coordinate body on each side is the convex hull of the signed I and Z axes and the points (±p(t),±p(t),±t), with signs independent. To prove this, maximize a linear functional with coefficients f,g,h. Draw the first effect with probability proportional to trace, writing z,u for its normalized Z,U expectations. They have zero means and z²+u² ≤ 1. The independent spectator reading has normalized V expectation v of mean zero. Binary processing gives at most the mean of |f+gz+huv|. The chord at v=±1 bounds this by the mean of

$$\max(|f+gz|,H\sqrt{1-z²}),\qquad H=|h|.$$

Set D=max(|f|,|g|), A=|f|+|g|. Reflect z so the straight branch has value A at 1 and 2D−A at −1. If H≥A the maximum is H. Otherwise the optimal mean is max(D,(A²+H²)/(2A)). Indeed the line through (1,A) with that intercept dominates the absolute affine function at both endpoints. It dominates the semicircle by the [tangent calculation](SQUARE_RARE_ANGLE.md), since increasing the intercept while fixing the right endpoint raises the line throughout the interval. Signed axes attain D and the curve with t=H/A attains the other term. All sign variants are available by reversing the Z axis, flipping the transverse output and negating the answer. This proves the convex hull statement by equality of support functions.

## Optimize both questions on both sides

By separate linearity choose generators. If one is an I or Z axis, the CHSH sum is at most 2. For an axis against a curve on the same side, the two support queries on the opposite side have (D,A,H) equal to (1+p,1+2p,t) and (1−p,1,t), in either order. Their values are 1+p and 1−p. Two axes also give at most 2.

Otherwise order Alice's amplitudes a≤b and Bob's r≤s. Each coordinate can choose its signs independently. In a CHSH expression the product of the four signed terms is negative when all magnitudes are positive, and any arrangement with odd negative count is available. Place the single minus on the smallest product. Zeros follow by continuity. This gives

$$2[p(a)(p(r)+p(s))+p(b)(p(r)−p(s))]+c[s(b+a)+r(b-a)].$$

For c=1 the derivative in s is (a+b)[1−s(b−a)] ≥ 0, and likewise in b. Thus take b=s=1. For general c the derivative replaces 1 in the bracket by c. In maximizing we may first raise b,s to at least c if necessary. When b−a and s−r are at most c **during** the move to 1, the same monotonicity applies. In particular this holds if a,r≥1−c.

For c≥0.95 the remaining case cannot beat 2. Suppose a<1−c, exchanging players if needed. At c=1 raising b,s to one bounds the excess above 2 by

$$(1-a)(1-r)[(1+a)(1+r)/2-1] ≤ a²/2,$$

using the maximum of the quadratic in 1−r. Moving back to c subtracts at least (1−c)c² since s(b+a)+r(b−a) ≥ sb ≥ c². This dominates the possible excess. Thus the optimum for c≥0.95 is the larger of 2 and the maximum at b=s=1.

Fixing (1−a)(1−r) now fixes the transverse term. The diagonal term is largest at a=r by the arithmetic–geometric mean inequality applied to 1−a and 1−r. Differentiating S gives 2(1−t)[c−t(1+t)], so the maximizing t solves t(1+t)=c. The optimized curve increases strictly with c. The full maximum is nondecreasing by the sign optimization above, so no smaller c can regain an advantage.

The [rational calculation](square_gold.py) brackets the root by bisection and bounds the diagonal and transverse terms separately. [Tests](test_square_gold.py) check all 400 raw outcomes for each of two rational designs, both marginals, sign optimization and the threshold. The global bound in this family is a written proof.

[Opening a second transverse direction](SQUARE_AZIMUTH.md) changes the optimal plan and gives two exact transitions for binary reply menus.
