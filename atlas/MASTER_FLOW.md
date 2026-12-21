# Which records can change without losing purity?

Assign each basis word i a fixed real value qᵢ. Two words may carry the
same value. The expected reading is B = Σᵢ qᵢ ρᵢᵢ. For example, assigning
one to a set of words and zero elsewhere measures its total population.

Take a finite Hermitian trajectory and Hermitian drive obeying

    ρ̇ᵢⱼ = −i[H,ρ]ᵢⱼ − Rᵢⱼ ρᵢⱼ

with nonnegative rates and zero diagonal rates. Assume Rᵢⱼ ≥ g > 0
whenever Hᵢⱼ ≠ 0 and qᵢ ≠ qⱼ. Other transitions can be fully protected.
Define purity P = Tr(ρ²) and the integrated squared drive

    E_q = ½ ∫₀ᵀ Σᵢⱼ (qᵢ − qⱼ)² |Hᵢⱼ|² dt.

For T ≥ 0, positive finite E_q and the interval integrability conditions
in [master_transfer](MasterFlow.lean), Lean proves

    g [B(T) − B(0)]² ≤ E_q [P(0) − P(T)].

Consequently a drive that preserves final purity must preserve this
expected reading. Internal dynamics within a group of equal values can
still be extensive. The bound concerns the change between endpoints.
E_q is a control budget with units of inverse time for dimensionless q.
It measures neither heat nor work.

## Where the factors come from

Hermiticity makes Im(Hᵢⱼ ρⱼᵢ) antisymmetric. Pairing opposite directions
gives Ḃ = Σᵢⱼ (qᵢ − qⱼ) Im(Hᵢⱼ ρⱼᵢ). Trace cyclicity cancels the
commutator from the purity derivative, leaving −Ṗ = 2 Σᵢⱼ Rᵢⱼ |ρᵢⱼ|².

The ordered channels in [TransferPurity](TransferPurity.lean) have
hᵢⱼ = (qᵢ − qⱼ) Hᵢⱼ / 2. Use zᵢⱼ = ρⱼᵢ where hᵢⱼ is nonzero and zero
elsewhere. Their cost at auxiliary rate g/2 is bounded by −Ṗ. Doubling
the integrated channel inequality gives the displayed result.

For the [endpoint register](TRANSFER_PURITY.md), assign −1 to the source,
+1 to the target and 0 elsewhere. Excluding direct coupling leaves
unit differences on the active pairs. Hermiticity cancels the factor
½ against the two orientations, giving the earlier E. This identification
is on paper. A protected direct coupling between distinct readings
violates the gap hypothesis and can bypass the bound.

Run atlas/check-master-flow.sh for the matrix identities and integrated
bound. The evolution equation and regularity are inputs. The proof
does not construct the bath, establish physicality for arbitrary rates,
or derive a six-site entanglement threshold.
