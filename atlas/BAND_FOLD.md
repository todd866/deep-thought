# When does a magnitude record determine the signed signal stably?

The [analytic fold](ANALYTIC_FOLD.md) rules out a common recovery guarantee over a broad analytic class. Restricting the model changes the answer.

## Stability for a fixed family

Let E be a finite-dimensional real normed space of parameters. A reading at t is the absolute value of a continuous linear functional F(t) on E. Assume the signed signal t ↦ F(t)u is real analytic on the line for every u, and that a signal vanishing identically has zero parameters.

There is a finite set of sample times and a constant c > 0 such that magnitude readings differing by at most δ there imply

    min(‖u−v‖, ‖u+v‖) ≤ δ/c.

The samples depend on the family but work for all parameters. A prescribed finite set of independent real harmonics is one example. An unrestricted continuum of frequencies inside a bounded band need not give a finite-dimensional family.

**Proof idea.** For any two nonzero parameters there must be a time where both signed signals are nonzero. Otherwise their sum and difference have the same magnitude everywhere. [Analytic rigidity](SMOOTH_FOLD.md) then forces one parameter to vanish. Compactness of the pair of unit spheres gives a finite set of times and a positive margin for simultaneous visibility. Apply that margin to the normalised sum and difference of the two candidate parameters. At each time, one of their absolute sum or difference is exactly the magnitude discrepancy. The proof is existential and does not prescribe optimal sample times.

## A family with two unknowns

On −1 ≤ x ≤ 1 define P(x) = ((1+x)/2)^n for positive integer n. Observe

    |a P(x) + b P(−x)|.

The two known shapes localise at opposite ends as n increases. Taking x = sin t gives a trigonometric polynomial with frequencies at most n by elementary expansion. The parameter count stays two.

Measure coefficient error by the smaller of the maximum coordinate differences after one global sign choice. Let K be a factor converting the largest discrepancy between two magnitude records into a bound on this error.

* **Whole interval.** Every valid K is at least 2^n. The coefficient pairs (1,1) and (1,−1) are distance 2 apart, but their records differ by at most 2^(1−n), with equality at zero.
* **Three positions.** At 1, −1 and 0 the records are |a|, |b| and |a+b|/2^n. The best K is exactly 2^n+1. The sum reading resolves the relative sign with an error cost of 2^n times the discrepancy, plus one endpoint discrepancy. Equality is attained by (A,A) and (A+1,−A) for A = (2^n+1)/2.

At n = 20 the two opposite relative signs above produce magnitude records differing by at most 1/524288. Taking infinitely many readings can improve the worst-case factor by at most one over the specified three samples. This comparison uses uniform discrepancy between records. If both records fit the same observation within ε, use δ = 2ε. It does not address averaging independent noise.

The parameter norm, the detector, and the shapes all matter. These bounds concern phase retrieval up to a global sign. They do not alone certify image topology under small geometric perturbations.

[Lean source](BandFold.lean) · [Exact rational tests](test_band_fold.py). Run `sh atlas/check-band-fold.sh` and `python3 -B -m unittest atlas.test_band_fold`.
