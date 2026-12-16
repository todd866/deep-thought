import CommitBit

/-! A known blank gives the observer a useful bit. If every memory
state is initially possible, a reversible update preserving the signal
cannot exclude a single possibility by its memory output alone. -/
namespace DeepThought.CommitRegister
open CommitBit
noncomputable section

def write : (ℂ × Bool) ≃ (ℂ × Bool) where
  toFun s := (s.1, s.2 ^^ bit s.1)
  invFun s := (s.1, s.2 ^^ bit s.1)
  left_inv s := by simp
  right_inv s := by simp

theorem undo (s : ℂ × Bool) : write (write s) = s := write.symm_apply_apply s

theorem blank (z : ℂ) : decode ‖z‖ 0 z.re (write (z,false)).2 = z := by
  simpa [write] using CommitBit.exact z

/-- Every output is possible at every fixed signal, regardless of memory size. -/
theorem any_output {X M : Type*} (F : (X × M) ≃ (X × M))
    (keep : ∀ s, (F s).1 = s.1) (x : X) (m : M) :
    ∃ b : M, F (x,b) = (x,m) := by
  obtain ⟨⟨y,b⟩,h⟩ := F.surjective (x,m)
  have e := keep (y,b)
  rw [h] at e
  change x = y at e
  subst y
  exact ⟨b,h⟩

/-- Project the joint observation back to candidate signals. -/
theorem compatible {X M Y : Type*} (F : (X × M) ≃ (X × M))
    (keep : ∀ s, (F s).1 = s.1) (fits : X → Y → Prop) (y : Y) (m : M) :
    {x | ∃ b, fits x y ∧ (F (x,b)).2 = m} = {x | fits x y} := by
  ext x
  constructor
  · rintro ⟨_,h,_⟩
    exact h
  · intro h
    obtain ⟨b,e⟩ := any_output F keep x m
    exact ⟨b,h,congrArg Prod.snd e⟩

/-- With arbitrary unknown memory even an exact horizontal coordinate
has worst-case reconstruction error equal to the radius. -/
theorem sharp {M : Type*} [Nonempty M] (F : (ℂ × M) ≃ (ℂ × M))
    (keep : ∀ s, (F s).1 = s.1) {r : ℝ} (hr : 0 ≤ r) (w : ℝ) :
    (∃ g : ℝ → M → ℂ, ∀ z : ℂ, ‖z‖ = r → ∀ b : M, ‖g z.re (F (z,b)).2 - z‖ ≤ w) ↔
      r ≤ w := by
  constructor
  · rintro ⟨g,hg⟩
    obtain ⟨m⟩ := ‹Nonempty M›
    let z := (r : ℂ) * Complex.I
    have hz : ‖z‖ = r := by simp [z, abs_of_nonneg hr]
    have zero : z.re = 0 := by simp [z]
    obtain ⟨b,hb⟩ := any_output F keep z m
    obtain ⟨c,hc⟩ := any_output F keep (-z) m
    have p := hg z hz b
    have q := hg (-z) (by rw [norm_neg, hz]) c
    simp only [hb,hc,Complex.neg_re,zero,neg_zero] at p q
    have tri := dist_triangle z (g 0 m) (-z)
    simp only [dist_eq_norm] at tri
    rw [norm_sub_rev z (g 0 m), sub_neg_eq_add z z, ← two_mul, norm_mul, hz] at tri
    rw [sub_neg_eq_add] at q
    norm_num at tri
    linarith
  · exact fun h => ⟨fun _ _ => 0, fun z hz _ => by simpa [hz] using h⟩

end
end DeepThought.CommitRegister
