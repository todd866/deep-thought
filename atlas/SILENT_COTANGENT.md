# What preserving the canonical pairing requires

Start with the [eleven-coordinate reversible machine](SILENT_REWIND.md) F and inverse G. Apply the standard cotangent lift. Each state x gains a covector p, a linear functional measuring displacements. The new update is

    (x,p) ↦ (F(x), p ∘ DG(F(x))).

This is a separate 22-dimensional construction. The [volume model](SILENT_VOLUME.md) added one expanding coordinate by hand. Here the momentum update is determined by the requirement that it pair with every transported displacement exactly as before. Indeed, every output displacement is DF(x)v for some v because F has a smooth inverse.

## Verified geometry

[Lean](SilentCotangent.lean) proves the general pairing identity, differentiates it, and cancels the symmetric second derivative terms to show preservation of the canonical symplectic form

    ω(u,v) = vₚ(uₓ) − uₚ(vₓ).

For the machine the lifted map is smooth, has a smooth inverse by the same lift with F and G interchanged, and projects to the original dynamics at every step. This preserves both the silent readings and the separate halt signal on encoded runs.

## A specific expanding direction

Let e point along the history coordinate. For n control states set B = 4(4n+1). In the interior of the encoded history interval, DF(x)e = e/B. Preserving the pairing forces the new momentum evaluated on e to equal B times its old value. Continuity extends the identity to both endpoints. After k steps starting with zero history,

    pₖ(e) = B^k p₀(e).

For the one-state overwrite this factor is 20 per step. This growth applies even during repeated instructions that erase no new information. It comes from the archive encoding. It cannot count erased bits or measure heat. If the initial component is zero it remains zero. Otherwise it eventually exceeds any fixed absolute bound.

The lift is a modelling choice. Symplectic preservation alone does not select that choice. This is a discrete map with exact real coordinates. No energy function, continuous-time dynamics, thermodynamic efficiency or physical implementation is implied.

Run `atlas/check-silent-cotangent.sh` for the 12 theorem checks and axiom audit.
