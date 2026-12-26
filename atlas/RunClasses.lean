import Mathlib
namespace DeepThought.RunClasses
noncomputable section
variable {R V C H : Type} [Fintype R]

-- Local names are injective only on the histories relevant to that incidence.
theorem matchLabels (p q : H → R) (hp : Function.Injective p) (hq : Function.Injective q) :
    ∃ e : Equiv.Perm R, ∀ h, e (p h) = q h := by
  classical
  let e := (Equiv.ofInjective p hp).symm.trans (Equiv.ofInjective q hq)
  refine ⟨e.extendSubtype,fun h => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem e _ (show p h ∈ Set.range p from ⟨h,rfl⟩)]
  change ((Equiv.ofInjective q hq) ((Equiv.ofInjective p hp).symm
    (Equiv.ofInjective p hp h))).val = q h
  rw [Equiv.symm_apply_apply]
  rfl

def update (P : C → V → Equiv.Perm R) (c : C) (x y : V) (r : R) :=
  (P c y).symm (P c x r)

omit [Fintype R] in
theorem flat (P : C → V → Equiv.Perm R) (c : C) (x y z : V) (r : R) :
    update P c y z (update P c x y r) = update P c x z r := by
  simp [update]

omit [Fintype R] in
theorem reversible (P : C → V → Equiv.Perm R) (c : C) (x y : V) (r : R) :
    update P c y x (update P c x y r) = r := by
  simp [update]

-- Every legal prefix has a visible vertex and a code. Across an edge the
-- two incident prefixes have the same entry name inside that cube.
theorem glue (atV : H → V) (active : C → H → Prop)
    (code : H → R) (entry : C → H → R)
    (hc : ∀ h g, atV h = atV g → code h = code g → h = g)
    (he : ∀ c h g, active c h → active c g → atV h = atV g →
       entry c h = entry c g → h = g) :
    ∃ P : C → V → Equiv.Perm R, ∀ c h g, active c h → active c g →
      entry c h = entry c g → update P c (atV h) (atV g) (code h) = code g := by
  have localMap (c : C) (v : V) : ∃ e : Equiv.Perm R,
      ∀ h : {h // active c h ∧ atV h = v}, e (code h.val) = entry c h.val := by
    refine matchLabels (H := {h // active c h ∧ atV h = v}) (fun h => code h.val) (fun h => entry c h.val) ?_ ?_
    · intro a b hab
      exact Subtype.ext (hc _ _ (a.property.2.trans b.property.2.symm) hab)
    · intro a b hab
      exact Subtype.ext (he c _ _ a.property.1 b.property.1
        (a.property.2.trans b.property.2.symm) hab)
  choose P hP using localMap
  refine ⟨P,fun c h g ah ag eq => ?_⟩
  unfold update
  apply (P c (atV g)).symm_apply_eq.mpr
  exact (hP c (atV h) ⟨h,ah,rfl⟩).trans
    (eq.trans (hP c (atV g) ⟨g,ag,rfl⟩).symm)

end
end DeepThought.RunClasses
