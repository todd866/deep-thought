import ScatterSplice

/-! Measuring the squared amplitudes of the first N scalar coordinates
cuts an exact budget into sign labels and one remaining shell. -/
namespace DeepThought.ScatterPrefix
open ScatterSplice ScatterShell
noncomputable section
variable {N : ℕ}

def signs (a : Fin N → ℝ) (b : Fin N → Bool) : Fin N → ℝ :=
  fun i => if b i then a i else -a i

def rest (a : Fin N → ℝ) (q : ℝ) : ℝ := q - ∑ i, (a i)^2

def slice (a : Fin N → ℝ) (q : ℝ) : Set Pair :=
  {p | p ∈ shell q ∧ ∀ i, (front N p.1 i)^2 = (a i)^2}

def splice (a : Fin N → ℝ) (q : ℝ)
    (x : (Fin N → Bool) × ↥(shell (rest a q))) : Pair :=
  (ScatterSplice.join (signs a x.1) x.2.val.1, x.2.val.2)

theorem signed_square (a : Fin N → ℝ) (b : Fin N → Bool) (i : Fin N) :
    (signs a b i)^2 = (a i)^2 := by simp [signs]

theorem embedding {a : Fin N → ℝ} (ha : ∀ i, 0 < a i) (q : ℝ) :
    Topology.IsEmbedding (splice a q) := by
  let split : Pair → (Fin N → ℝ) × Pair :=
    fun p => (front N p.1, tail N p.1, p.2)
  have hs : Continuous split :=
    ((continuous_front N).comp continuous_fst).prodMk
      (((continuous_tail N).comp continuous_fst).prodMk continuous_snd)
  have hc : Continuous (signs a) := continuous_of_discreteTopology
  have inj : Function.Injective (signs a) := by
    intro b c h
    funext i
    have e := congrFun h i
    cases eb : b i <;> cases ec : c i <;> simp [signs, eb, ec] at e ⊢ <;> linarith [ha i]
  have ct : Continuous (splice a q) := by
    exact ((continuous_join N).comp ((hc.comp continuous_fst).prodMk
      (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))).prodMk
        (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))
  have eq : split ∘ splice a q = Prod.map (signs a) Subtype.val := by
    funext x
    simp only [Function.comp_apply, split, splice, front_join, tail_join, Prod.map]
  apply Topology.IsEmbedding.of_comp ct hs
  rw [eq]
  exact (hc.isClosedEmbedding inj).isEmbedding.prodMap Topology.IsEmbedding.subtypeVal

theorem range_splice (a : Fin N → ℝ) (q : ℝ) :
    Set.range (splice a q) = slice a q := by
  ext p
  constructor
  · rintro ⟨⟨b, ⟨⟨v,w⟩, hv, hw, he⟩⟩, rfl⟩
    change mass v + mass w = rest a q at he
    let u := ScatterSplice.join (signs a b) v
    have ht : tail N u = v := tail_join _ _
    have hf : front N u = signs a b := front_join _ _
    have hu := (finite_tail_iff N u).mp (by rw [ht]; exact hv)
    change (u,w) ∈ slice a q
    refine ⟨⟨hu, hw, ?_⟩, ?_⟩
    · change mass u + mass w = q
      rw [mass_split N hu, ht, hf]
      simp only [signed_square]
      unfold rest at he
      linarith
    · intro i
      change (front N u i)^2 = _
      rw [hf, signed_square]
  · rintro ⟨⟨hu, hw, he⟩, h⟩
    have choose (i : Fin N) : ∃ b : Bool, (if b then a i else -a i) = front N p.1 i := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h i) with e | e
      · exact ⟨true, e.symm⟩
      · exact ⟨false, e.symm⟩
    let b := fun i => (choose i).choose
    have hb : signs a b = front N p.1 := funext fun i => (choose i).choose_spec
    have htail : (tail N p.1, p.2) ∈ shell (rest a q) := by
      refine ⟨(finite_tail_iff N p.1).mpr hu, hw, ?_⟩
      rw [mass_split N hu] at he
      simp only [h] at he
      change mass (tail N p.1) + mass p.2 = rest a q
      unfold rest
      linarith
    refine ⟨(b, ⟨_, htail⟩), ?_⟩
    simp only [splice, hb, join_split]

def classify {a : Fin N → ℝ} (ha : ∀ i, 0 < a i) (q : ℝ) :
    ((Fin N → Bool) × ↥(shell (rest a q))) ≃ₜ ↥(slice a q) :=
  (embedding ha q).toHomeomorph.trans (Homeomorph.setCongr (range_splice a q))

end
end DeepThought.ScatterPrefix
