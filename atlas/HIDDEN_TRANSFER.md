# How much hidden memory does partial transfer require?

A uniform n-bit system and an independent biased register pass through a
permutation. The observer loses the outgoing register. Let d(w) be the
visible probability divided by 2⁻ⁿ, minus one. Write b = Pr(1) − Pr(0)
for the input register bias. Assume n ≥ 1 and b ≠ 0.

Each visible word has exactly two preimages, hence d takes values in
{−b, 0, b}. Dropping coordinate i gives relative deviation
(d(w) + d(flipᵢ w))/2 from the uniform marginal. If every such deviation
has magnitude strictly below |b|/2, each is zero by discreteness.
[Parity rigidity](ParityRigidity.lean) then forces d to alternate signs
across the cube. It either vanishes everywhere or has magnitude |b|
everywhere. In the latter case parity recovers the old register up to
inversion. The [transfer identity](RECORD_TRANSFER.md) gives zero or
full transfer of the entropy deficit.

The strict threshold is sharp for n ≥ 2. Give one adjacent pair deviations
+b and −b and all other words zero. Assign both incoming labels 1 to the
first pair of output slots, both 0 to the second, and one each elsewhere.
The two labels occur equally often, so a bijection exists. The largest
relative marginal deviation is |b|/2 and the transferred fraction is 2/2ⁿ.

## One extra fair bit suffices

Keep a fair independent selector unchanged. If set, exchange parity with
the register by toggling a designated bit when they differ. Otherwise
do nothing. This permutation is its own inverse. Hide both the outgoing
register and selector. The visible density deviation is now ±b/2,
with the sign determined by parity. Every proper marginal stays uniform.

For a fixed input register, the parity agrees with it 75% of the time.
The visible order is 1 − H₂(3/4) ≈ 0.18872 bits. Halving the bias does
not halve the entropy deficit. Conditional on the selector the two branches
average 0.5 bits of visible order. The difference, about 0.31128 bits,
is mutual information between the selector and the visible system.
This is a static information balance. No physical erasure is assumed.

[Lean](HiddenTransfer.lean) proves the discrete threshold implication,
parity decoder, entropy dichotomy, reversible selector and intermediate
bias with exact concealment. Sharpness construction and entropy numbers
above are paper calculations. The [tests](test_hidden_transfer.py)
enumerate all balanced labels for n = 2, 3 and run the forward selector
through n = 8. Run atlas/check-hidden-transfer.sh and
python3 -B atlas/test_hidden_transfer.py.
