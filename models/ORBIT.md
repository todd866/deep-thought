# When can one number carry a whole phase?

A sensor reads a unit circle. A decoder sees one scalar, with no timestamp, previous reading, or other cue. Ask for the point in the plane. What could a perfect fit on a finite test actually tell us?

## Two experiments with different answers

Pick **any finite set** of phases. A projection of the form x + r y separates them perfectly. Each distinct pair rules out at most one slope r. A lookup table can then recover every sampled point. This requires exact readings.

Now allow **every phase**. Any continuous real encoder gives equal readings on at least one pair of opposite points. Any decoder must miss at least one member of the pair by at least one unit of Euclidean distance. Always guessing the centre attains that worst-case error. Storing the two real coordinates instead attains zero. The circle itself has one intrinsic dimension. The obstruction concerns the shape of the space available for the record.

[OrbitCode](OrbitCode.lean) proves the finite fit, uniform lower bound and both matching constructions. It also proves a sampling bound. Suppose the test points cover the circle to chord distance ε and a move by at most ε from each sample changes its encoding by at most η. With errors up to η the worst reconstruction error on the samples is at least 1 − ε. No regularity of the decoder is required.

[Batson et al.](https://arxiv.org/abs/2102.08380) studied how topology constrains autoencoders. Here the test concerns an intervention chosen in advance. It does not measure the intrinsic dimension of an AI.

## A test using only recorded numbers

Arrange the phases in two tracks. The second is opposite the first at each step. The first starts at z and ends at −z, so the endpoints exchange places. A scan at 2n equally spaced angles is one example. Let M be the largest change in either track over one step, including the wrap back to the start.

**Some opposite pair differs by at most M.** The signed difference between tracks finishes with the opposite sign to its start. It changes by at most 2M per step, so it cannot pass directly from above M to below −M. The factor is sharp on the four readings 1, 1, −1, −1. This proof needs no continuity between samples.

If the minimum opposite gap is d, the first error radius allowing a shared scalar is **d/2**. Both readings can reach the midpoint. At smaller radii every opposite pair has disjoint error intervals. A different pair of phases may collide sooner. [OrbitScan](OrbitScan.lean) proves the interval threshold, the exchange bound, and the error of at least one for any decoder at a shared reading. This is a worst-case test, with no probability of observing the error implied.

```sh
echo '{"values":[3,1,-3,-1]}' | python3 -B models/phase_pairs.py
```

All four readings differ. At indices 1 and 3, the readings +1 and −1 can both arrive as zero with error one. Here M = 4 and d = 2. The [checker](phase_pairs.py) accepts 2 to 4096 readings, an even count, expressed as integers or rational strings. It reports the opposite pair, the midpoint, and the closest unrestricted pair separately. The user of the data must establish that the pairs really are opposite and that the decoder receives only the indicated scalar.

## Which starts can actually produce a collision?

Let T be a continuous change on a metrizable space X. Let K be a compact set of admissible starting states. The question is whether **every** continuous scalar u on X has **some** x in K with u(Tx) = u(x). The witness may depend on u.

* For connected K the answer is yes exactly when K contains one whole forward orbit x, Tx, T²x, … . K need not be invariant.
* For arbitrary K the answer is yes exactly when every partition of K into two disjoint closed sets leaves one whole forward orbit in one of the sets.
* For a half-turn and connected K, containing one antipodal pair suffices. The closed upper semicircle works even though the rest of the shifted arc leaves K. Its two endpoints alone fail. The horizontal coordinate separates them.

Only the start must lie in K. For recovery on K alone, restrict the starts to K ∩ T⁻¹K and check the resulting set afresh. The two endpoints of the semicircle illustrate why. A fixed point is a trivial collision. To infer a decision error the two targets must actually differ. Avoiding the specified pairs does not imply full recovery.

### How the converse works

If a scalar avoids all collisions, its change has strictly positive and strictly negative regions. On compact K these are disjoint closed pieces. No orbit can remain in either piece because the change has a positive minimum magnitude there and the scalar is bounded.

Conversely, take a closed partition A, B with neither piece retaining an orbit. Compactness gives a uniform finite escape time N from A. Choose a continuous p in [0,1] equal to one exactly on A and zero exactly on B. Form the continuous scores

    s₀(x) = 0
    sₙ₊₁(x) = p(x) [1 + sₙ(Tx)].

Each extra step contributes at most one. Equality requires the entire corresponding run to stay in A. Thus sₙ₊₁ for n = N strictly decreases along T from A and vanishes on B. Subtract the analogous score for B. The result strictly decreases from A and increases from B.

The proof runs through [compactness](OrbitStay.lean), [separation](OrbitPaint.lean), [the countdown](OrbitScore.lean) and [the equivalence](OrbitCriterion.lean).

### A finite test for disconnected starts

With finitely many disjoint compact connected pieces, mark the pieces touched by each **whole** forward orbit staying in K. A two-colouring escapes the obstruction precisely when every marked set contains both colours. [OrbitComponents](OrbitComponents.lean) proves the reduction. Singletons force a collision. For pairs only, this is the usual bipartite graph test.

```sh
echo '{"components":3,"orbits":[[0,1],[1,2],[2,0]]}' | python3 -B models/orbit_audit.py
```

The triangle is forced. Delete any edge and a two-colouring works. The [checker](orbit_audit.py) returns a conflict minimal under deletion (exit 0), a colouring (1), an unresolved limit (2), or malformed input (3). It accepts 1–256 components and at most 2048 orbit lists. The branching search shares a 250,000 node limit across solving and reducing the witness. A truncated orbit can give a false conflict. Missing orbits can give false clearance. Neither Python checker nor the conversion from experimental data has an end-to-end Lean proof.

## From a scalar to a winding class

On the countable product of circles, fix a shift a and a multiplicative reference h. For every continuous phase readout f homotopic to h, must some allowed z satisfy f(az) = h(a) f(z)? [OrbitPhase](OrbitPhase.lean) proves that the same criterion answers this exactly. A real lift of the correction f/h turns a scalar collision into the desired response. In the other direction, applying arctan to a separating scalar confines its phase correction to an arc with no wraparound.

When h(a) = −1, the response is a reversal. Repeating the intervention is a mathematical test of the set of starts. It need not describe the natural time evolution. The [full-space threshold](PHASE.md) alone makes no prediction about how often a physical system will visit a witness.

## Keeping every calibration reading fixed

Keep the sensor fixed on a closed calibration set S. Suppose the compact set K of starts and its translate aK are disjoint. If both members of one admissible pair lie in S, their relative response is already determined. Otherwise [OrbitResponse](OrbitResponse.lean) lets us choose **any single phase ratio q** and achieve it simultaneously at every start, with unchanged winding class and unchanged readings on S.

Here is why. We want a real correction that vanishes on S and rises by one from each z to az. Write d for distance to S and put D(z) = d(z) + d(az) + dist(z,K), taking the distance to an empty set as one. This is positive because no admissible pair lies entirely in S. Assign −d(z)/D(z) at z in K and d(az)/D(z) at az in aK. Their difference is one. A continuous separator between the disjoint sets interpolates the two formulas elsewhere. Scaling that correction controls the phase ratio without changing any calibrated value.

### Two voices, identical solo tests, opposite predictions

Let the reference angle be 5A − 7B. Hold the initial phases equal and shift by (+15°, −15°). The reference reverses at every start. [OrbitCalibration](OrbitCalibration.lean) proves that a second instrument can show **no change at any such start**, while matching every solo reading. The shifted diagonal is disjoint from the original one. The sole synchronous start on a solo axis is (0,0), whose shifted point is off both axes.

An explicit smooth real correction in radians uses α = π/12. Define

    g(A,B) = (1 − cos A)(1 − cos B)
    D(x) = (1 − cos x)² + (cos x − cos α)²
    w(A,B) = (1 − cos(A − B)) / (1 − cos(2α))
    u(A,B) = π g(A,B) [w(A,B)/D(A−α) − (1−w(A,B))/D(A)].

D is positive and g vanishes on both solo axes. From (x,x) to (x+α,x−α), w goes from zero to one. The identity g(x+α,x−α) = (cos x − cos α)² makes the increase of u exactly π. Adding u to the reference turns its half-turn into a full turn. The displayed formula is a hand derivation. The general existence result is formalised. No bound on the sensor's derivative or bandwidth is imposed.

### What a gain limit would change

Measure circle distance d by the shorter arc in radians. On pairs take the larger of the two distances. Fix the real periodic correction to zero on both solo axes. The least **Lipschitz constant of this correction** that cancels the reversal from all synchronous starts is 12. This is an analytic bound on the correction, not the sensitivity of the whole instrument.

The start (0,0) is calibrated. Its shift is at distance α, and the correction there must be an odd multiple of π. This forces a gain of at least π/α = 12. To attain it, multiply the following maximum by 12.

    V(A,B) = max(−min(d(A,0),d(B,0)),
                 min(0,d(A,B)/2 − α),
                 α − max(d(A,α),d(B,−α))).

Each entry is 1-Lipschitz. The maximum is zero on the axes. On the diagonal put t = d(x,0). The first two entries give −min(t,α). For t ≤ π−α the farther of α and −α lies at distance t+α. For t ≥ π−α the farther distance is at least π−α. Thus the third entry never raises that diagonal value. On the shifted diagonal the second entry is zero and the maximum is max(0,α−t). The gain in V is exactly α for every x.

The minimum cannot be attained by a differentiable correction at the origin. The two calibrated axes force its derivative to vanish. Saturating the bound between (0,0) and (α,−α) requires saturation on every initial fraction of that segment. [Exact grid tests](test_orbit_gain.py) check six resolutions from 24 to 144 ticks per turn, as well as a floating-point check of the separate smooth formula. The gain argument is not formalised in Lean.

The models agree on every solo observation. They can disagree at a synchronous start itself. For example, the correction at (α,α) is −π and at its shifted point (2α,0) it is zero. **One extra calibration at (α,α)** against the reference fixes both ends of that pair, so an everywhere unchanged response becomes impossible. This is a direct experimental use of the criterion.
