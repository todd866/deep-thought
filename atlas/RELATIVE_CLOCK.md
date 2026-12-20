# When equal clock amplitudes hide a continuum

The [return clock](RETURN_CLOCK.md) compared a rotating mode to its
stored initial value. Two adjacent modes can supply their own reference.
In this instrument the number of possible states changes sharply when
their amplitudes coincide.

Take n ≥ 2 complex modes with Xₖ(t) = xₖ exp(2πikvt/n) and
v = 1 + Σₖ |xₖ|². Pick a and b = a+1 < n. Begin at an alignment,
meaning xₐ ≠ 0 and xᵦ/xₐ is positive real. This start condition matters.
The detector reports an event whenever

    ((Xᵦ/Xₐ) / |Xᵦ/Xₐ|)ⁿ = 1.

The ratio's phase advances by 2πvt/n, so events occur at precisely
m/v for integer m. These are n equally spaced phase gates per relative
turn. Full alignment alone would give every nth event.

At each event report the complex Fourier readings at all sites except
j = −m mod n, using the [moving sensor mask](MOVING_BLIND_SPOT.md).
Also include one independently measured event interval. Neither clock
amplitude nor their ratio is in the record. The trigger uses no saved
mode, but still requires a phase comparison. The mask uses a counter.
The law assumes a continuous parameter. This is a model of event
generation, with no derivation of time itself.

## The exact distinction

The site readings force every candidate y to differ from x by a
constant complex offset. The interval fixes |S| where S = Σₖ xₖ.
Both facts follow from the previous return clock. They leave open
the phase of S. The new condition is initial alignment of the two
candidate clock modes.

* **Unequal amplitudes.** The common difference d = xᵦ − xₐ = yᵦ − yₐ
  is nonzero. Both xₐ and yₐ are real multiples of d. Thus S(y) must
  lie on the line through S(x) parallel to d and on the circle of
  radius |S(x)| about zero. At most two states survive. The second
  intersection can fail alignment, so the bound is an upper limit.
* **Equal amplitudes.** Alignment now gives xᵦ = xₐ. Adding any
  common offset preserves equality. Every point on the circle occurs
  except S(x) − n xₐ if that point lies on it, because both clock modes
  would vanish there. When S(x) = 0 the circle reduces to a point.

[RelativeClock.lean](RelativeClock.lean) proves the trigger rule, the
two-state upper bound and its attainment, and the equal-mode criterion.
The latter two cases can be seen with modes 1 and 2 on a three-site ring.

| Starting state | Other states giving the same record |
|---|---|
| (−6, 1, 2) | Exactly (−4, 3, 4) besides itself. Both have v = 42. |
| (2, 1, 1) | Add (4 exp(iθ) − 4)/3 to every mode for any θ. |

The second example has nonzero reported site readings, so a continuum
can survive even when the measured signal is present. It is a consequence
of the equal-mode criterion. The Lean theorem wholeCircle also gives a
constant-spectrum example.

## Control and reproduction

Timestamps alone give only v. For n = 2 the spectra (1,2) and
(√2.5,√2.5) both give v = 6 and the same trigger times. Their site 1
readings at zero differ. The bound needs the site data and a known
initial alignment, and makes no inference about finite precision.

Run `sh atlas/check-relative-clock.sh` for the Lean audit and
`sh atlas/check-tests.sh -p test_relative_clock.py` for finite checks.
