# How much can one tilted measurement buy?

Keep the [nonlinear merge](SQUARE_RARE.md), the all-X second column and the four-cell embedding. Bob may choose any first-quadrant tilt xZ+tX on the first site of column zero, with x²+t²=1. Alice can redesign both simultaneous block measurements and all her legal replies. The hidden phase-sign product has mean c in [0,1] and every proper nonempty sign moment vanishes.

* At c=1 the best win probability in this family is approximately **0.89030405295144**. The earlier 641/720 is about 0.89027778.
* The family beats 8/9 exactly above a critical c strictly between 0.986171291379 and 0.986171291380. Keeping the original plan fixed required c above 73/74, about 0.98648649.
* These are thresholds for the specified distribution of signs. No hardware error rate or general quantum limit follows.

## Optimize Alice first

Write q=tan(θ/2) with x=cos θ and t=sin θ. Then a=(1+x)/2=1/(1+q²) and t=2qa. For the two rows let k be c(1+t/2) and c(1−t/2), respectively. The best contribution of each row to the CHSH sum is

$$L(k)=\max\{1/2, k+\max(a-k,0)^2/(2a)\}.$$

By [row rounding and the independent-block argument](SQUARE_RARE.md#alices-exact-best-response), it suffices to average the larger of (1+xz)/2 and k√(1−z²) over first-block effects with mean z zero. If k≥a the maximum is k, attained by the two Y products with the appropriate sign. For k<a set r=k/a and p=(1−r²)/2. The line

$$a(1+r²)/2 + apz$$

dominates the semicircle since the difference of squares is a²[(1+r²)z/2+p]² and the line is nonnegative. If its intercept is at least 1/2, it dominates the straight branch too by equality at z=1. To attain the intercept take effects

$$p(I+Z),\qquad [(1-p)I-pZ±rU]/2.$$

They sum to identity and (1−p)²=p²+r². Return +1 on the first effect. Otherwise multiply the effect sign by the spectator V reading and the sign of the transverse coefficient in the row. This gives pa+rk. If the intercept falls below 1/2 then k²<a(1−a)=t²/4, so x²+4k²<1. Cauchy–Schwarz puts the entire semicircle below the straight branch. Returning +1 attains 1/2. This proves the formula for every c.

## Optimize the tilt

For 49/50 ≤ c ≤ 1 the maximum CHSH sum is the maximum on [0,1] of

$$F_c(q)=2c+\frac{[1-c(1-q+q²)]²}{2(1+q²)}.$$

Indeed this expression uses k for the first row and the curved response formula for the second, whose k never exceeds a. It is always attainable. At q=1/2 its gain above 2c is at least 1/40. If the second row instead chooses the constant branch, the total cannot exceed 3c/2+1/2, since the first row is bounded by max(a,3c/2). This gains at most 1/100. If the first row has k<a then cq<1−c, so the two numerators 1−c(1±q+q²) lie between zero and 2(1−c). Even using both curved responses gains at most 4(1−c)². Thus neither exception can improve the maximum.

The sign of the derivative in the interior is the sign of c−(1+c)q−cq³. This decreases strictly and has a unique zero between 0 and 1/2. At perfect correlation q is approximately 0.4533976515. The winning probability is (14+F)/18. For an entirely rational choice q=5/11 yields axis (48Z+55X)/73, r=91/121 and win probability 141553/158994.

Each L is continuous and nondecreasing in c. On the high-correlation interval each F increases strictly with c since its derivative in c is at least 1. Its optimized value is continuous by compactness. The [rational calculation](square_rare_angle.py) brackets the maximizing root by 64 bisections and bounds the numerator and denominator separately. It gives values strictly below and above 2 at the stated endpoints. Monotonicity excludes a lower window of advantage.

[Tests](test_square_rare_angle.py) check the root brackets, threshold, selected angles and direct [Born counts](square_rare.py) for two rational designs. The optimization argument is written mathematics.

[Allowing Bob three outcomes](SQUARE_GOLD.md) on his first site improves both the optimum and the threshold within the four-cell game.
