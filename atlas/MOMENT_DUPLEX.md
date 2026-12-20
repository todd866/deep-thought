# Reversible collective readout with a workspace

The [single-bank construction](MOMENT_CONE.md) overwrote its input.
[MomentDuplex](MomentDuplex.lean) gives each mode a second bounded real
register and reads the weighted moment of that second bank. For a target
at index k and t ≥ 1 nearest-neighbour layers, the exact threshold with
a blank second bank is unchanged.

    G(k,t) = ∑ 25⁻ʲ   over max(0,k−t) ≤ j ≤ k+t.

Below G, the sign of one final reading recovers the target ±1. At or
above G, every adaptive local plan admits identical replies and the same
decision on opposite inputs under worst-case bounded errors. This upper
bound allows irreversible transformations too.

## How to undo a broadcast

The first layer uses the original amplitude at k to control the second
registers at k and its immediate neighbours. Each gate exchanges zero and
the control value, leaving every other value fixed. Later layers use the
already written inner registers to control the next outer pair. Controls
remain unchanged during each layer. Applying a layer twice is the identity
even for initially occupied registers.

After t layers the illuminated interval holds the target value. Read its
collective sign and apply the same layers in reverse order. This restores
both banks exactly in t further layers given a nondisturbing read. The
external observer's record is separate.

## How many blanks suffice?

For any L ≥ 0, the first L+t workspace registers being zero suffices if

    |error| + (25/12) 25⁻ᴸ < G(k,t).

The rest may hold arbitrary bounded values. Locality protects the first L
outputs from that uncertainty. This sufficient bound need not be tight.
Every fixed positive gap below G therefore requires only finitely many
prepared blanks.

The model permits exact, discontinuous classical controlled exchanges.
It does not demonstrate smooth oscillator dynamics, energy conservation,
free preparation of blank registers, or the same result without workspace.
Run `sh atlas/check-moment-duplex.sh` from the repository root.
