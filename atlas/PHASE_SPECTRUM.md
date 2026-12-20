# Identical power spectra, different record costs

Take the two [amplified report families](PHASE_AMPLIFY.md), each with
N = 7m distinct coordinates. Treat the reports as the locations of equal
point masses, or as delays in a bank of equal-strength oscillatory signals.
For normalised complex amplitude and a diagonal bispectrum value write

    F(t) = (1/N) Σⱼ exp(i t yⱼ)
    B(t) = F(t)² conjugate(F(2t)).

Lean verifies three facts about these same families.

* Their powers |F(t)|² coincide for every real angular frequency t.
* At t = 100π/3 the complex B values differ by at least 1/343 for every
  positive m. The bound is conservative and independent of system size.
* In the shared drift and jitter model with m ≥ 2, the required extra
  records are 5m+2 and 6m+1 bits. No rule given just the entire power
  spectrum can give both exact answers.

## What the second harmonic reveals

Expanding the squared amplitude gives a sum over all signed pairwise
differences. The two histograms coincide. The bispectrum instead retains
the phase combination between a frequency and its second harmonic.
Translating all positions by the same amount leaves this combination intact.

At the chosen frequency the base point spacing gives z = exp(iπ/3).
The seven-point sums are 3+z and 1+3z. At the second harmonic both are
2+z. Replacing each point with m offsets multiplies both signals at each
frequency by the same geometric sum. Each sum has real part at least m/2
because the added phases stay within π/3 of zero. Thus normalisation
cannot wash out the distinction.

If the input is promised to be one of these two families at known size,
a single complex bispectrum value with absolute error below 1/686 suffices
to identify it. This is a bound on the derived value. It does not specify
tolerable error on the raw measurements, guarantee reconstruction of
arbitrary inputs, or establish a physical oscillator mechanism.

[Lean](PhaseSpectrum.lean) proves `identical`, `translate`, `uniformGap`
and `robust`. Run `sh atlas/check-phase-spectrum.sh` and
`python3 -B -m unittest atlas.test_phase_spectrum`.
