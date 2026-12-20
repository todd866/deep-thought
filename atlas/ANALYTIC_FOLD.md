# Analyticity gives uniqueness without uniform stability

The [smooth fold](SMOOTH_FOLD.md) leaves a question about finite measurements. With a signed horizontal coordinate and the magnitude of the vertical coordinate, perfect continuous data determine a real-analytic vertical signal up to a global reflection. How reliable is that conclusion at a fixed positive error allowance?

Consider the fixed arc and a family of loops, with parameter k ≥ 2.

    arc(t)    = (cos t, sin² t)
    loopₖ(t)  = (cos t, sin² t · tanh(k sin t))
    read(x,y) = (x, |y|)

Both time parametrisations are real analytic. The arc retraces the graph y = 1−x². The loop distinguishes both signs of sin t whenever sin t is nonzero. Its image is homeomorphic to a circle. The two images are not homeomorphic. The loop has zero velocity at the two turns, so the claim concerns topology of the image and analyticity in time, without a regular immersion assumption.

## A single record compatible with either topology

Use maximum coordinate distance. At every real time, the readings differ by at most 2/k². For x = |sin t|, the vertical discrepancy is 2x²/(exp(2kx)+1). The bound follows from exp(kx) ≥ kx.

At phase −π/2 the loop's vertical coordinate is −tanh k, below −1/2. The entire arc has nonnegative vertical coordinate. Even choosing a different time on the arc cannot close this gap. For k = 100 the observed difference is at most 0.0002 throughout, while the physical separation at that phase exceeds 0.5.

For any positive absolute error allowance choose k large enough. The **exact record of the fixed arc** can also be reported for that loop within the allowance at every time. Hence no classifier required to tolerate arbitrary bounded errors can guarantee the correct image topology for this whole class, even with the complete record. A fixed pair can still be distinguished with sufficient precision. The adversarial error may vary with time. No statistical noise model is assumed.

## What the family costs

The loop has speed at most 4 in the maximum norm, independently of k. The time unit is phase in radians. The term tanh(kx) transitions more sharply around zero, while the factor x² limits its effect on speed. This construction does not impose a common bound on all higher derivatives, a common analytic continuation domain or a fixed physical equation of motion.

[Lean](AnalyticFold.lean) checks analyticity, the two image topologies, the uniform bound, the separated point, the quantifier over positive tolerances and the speed estimate. [Numerical checks](test_analytic_fold.py) use a stable hyperbolic tangent. Run `sh atlas/check-analytic-fold.sh` and `python3 -B -m unittest atlas.test_analytic_fold atlas.test_lag_orbit`.
