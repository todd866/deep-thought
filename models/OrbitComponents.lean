import OrbitStay

/-! Finite preconnected pieces reduce closed two-colour splits to component colours. -/
namespace DeepThought.OrbitComponents
open Set OrbitStay
noncomputable section

variable {X : Type*} [TopologicalSpace X]

def Colour (C : ι → Set X) (colour : ι → Bool) (b : Bool) : Set X :=
  ⋃ i, if colour i = b then C i else ∅

theorem unsplit_iff_colouring {ι : Type*} [Fintype ι] {T : X → X} {K : Set X}
    {C : ι → Set X} (hclosed : ∀ i, IsClosed (C i))
    (hpre : ∀ i, IsPreconnected (C i))
    (hdisj : Pairwise (fun i j => Disjoint (C i) (C j)))
    (hcover : (⋃ i, C i) = K) :
    Unsplit T K ↔
      ∀ colour : ι → Bool,
        Holds T (Colour C colour true) ∨ Holds T (Colour C colour false) := by
  classical
  constructor
  · intro h colour
    have hclosed_colour (b : Bool) : IsClosed (Colour C colour b) := by
      unfold Colour
      apply isClosed_iUnion_of_finite
      intro i
      split <;> simp [hclosed i]
    have hcover_colour : Colour C colour true ∪ Colour C colour false = K := by
      rw [← hcover]
      ext x
      simp only [Colour, mem_union, mem_iUnion]
      constructor
      · rintro (⟨i, hxi⟩ | ⟨i, hxi⟩)
        · by_cases hi : colour i = true
          · simp [hi] at hxi
            exact ⟨i, hxi⟩
          · simp [hi] at hxi
        · by_cases hi : colour i = false
          · simp [hi] at hxi
            exact ⟨i, hxi⟩
          · simp [hi] at hxi
      · rintro ⟨i, hxi⟩
        cases hcolour : colour i
        · exact Or.inr ⟨i, by simpa [hcolour] using hxi⟩
        · exact Or.inl ⟨i, by simpa [hcolour] using hxi⟩

    have hdisj_colour : Disjoint (Colour C colour true) (Colour C colour false) := by
      rw [disjoint_left]
      intro x hx hy
      simp only [Colour, mem_iUnion] at hx hy
      obtain ⟨i, hxi⟩ := hx
      obtain ⟨j, hxj⟩ := hy
      by_cases hij : i = j
      · subst j
        simp_all
      · by_cases hi : colour i = true
        · by_cases hj : colour j = false
          · simp [hi] at hxi
            simp [hj] at hxj
            exact (Set.disjoint_left.1 (hdisj hij)) hxi hxj
          · simp [hj] at hxj
        · simp [hi] at hxi
    exact h _ _ (hclosed_colour true) (hclosed_colour false) hdisj_colour hcover_colour
  · intro h A B hA hB hd hab
    have hpart (i : ι) : C i ⊆ A ∨ C i ⊆ B := by
      apply (isPreconnected_iff_subset_of_disjoint_closed.mp (hpre i))
      · exact hA
      · exact hB
      · intro x hx
        rw [hab, ← hcover]
        exact mem_iUnion.2 ⟨i, hx⟩
      · ext x
        constructor
        · intro hx
          exact (Set.disjoint_left.1 hd hx.2.1 hx.2.2).elim
        · intro hx
          simp at hx
    let colour : ι → Bool := fun i => if C i ⊆ A then true else false
    have hcolourA : Colour C colour true ⊆ A := by
      refine iUnion_subset fun i => ?_
      by_cases hi : C i ⊆ A
      · simp [colour, hi]
      · simp [colour, hi]
    have hcolourB : Colour C colour false ⊆ B := by
      refine iUnion_subset fun i => ?_
      by_cases hi : C i ⊆ A
      · simp [colour, hi]
      · simp [colour, hi]
        exact (hpart i).resolve_left hi
    rcases h colour with ha | hb
    · exact Or.inl (OrbitStay.mono ha hcolourA)
    · exact Or.inr (OrbitStay.mono hb hcolourB)

end
end DeepThought.OrbitComponents
