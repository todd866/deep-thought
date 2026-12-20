# Reading hidden oscillator memory

Take a record f in the [moment cube](MOMENT_FREEDOM.md) other than the
two alternating extremal corners. The freedom theorem supplies an index L
depending only on f and the number of features. For **every infinite binary
sequence**, there is a bounded amplitude vector c with those exact features
and that sequence encoded as ±1 at indices L, L+1, … .

[Lean](MomentAccess.lean) proves a reversible read protocol for this family.
Swap amplitude L+j with amplitude 0, read the sign of the zeroth moment,
then repeat the swap. The entire amplitude vector is restored. The same
state can therefore serve the next query in any order, assuming the
observation itself does not disturb it.

The zeroth moment is ∑ 25⁻ⁱ cᵢ. After the swap, the requested bit has
weight one. All other modes together contribute at most 1/24 in absolute
value. Additive error strictly below 23/24 preserves the sign at every
address. The strict bound matters for the general read lemma. A positive
leading amplitude of one followed by all −1 gives exactly 23/24.

## Why the allowed operations matter

If an operation preserves every amplitude below index k, the same sensor
can change by at most (25/12) 25⁻ᵏ (localLimit). Even two different
operations on the same initial state obey this bound if both leave the
prefix intact. At k = 8 the bound is about 1.37 × 10⁻¹¹. In contrast,
routing a chosen amplitude to index zero makes the sign robust to errors
approaching 0.9583. The local bound concerns change from a fixed prefix.
Different encodings of the same record may have different prefixes.

The proof assumes exact address selection, arbitrary swaps, and a
nondisturbing sensor. It assigns no time or energy cost to routing across
frequencies. A swap can change oscillator energy. This is an existence
result for prepared states and reversible access, with no construction
of a writable memory, spontaneous learning, or universal computation.

Run `sh atlas/check-moment-access.sh` from the repository root.
