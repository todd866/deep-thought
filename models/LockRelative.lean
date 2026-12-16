import LockBudget

/-! When every phase shares the same drift, a measured reference cancels it.
The independent error allowance is on the residual after that cancellation. -/
namespace DeepThought.LockRelative
open Real LockBudget
noncomputable section

variable {d : ℕ} {g : Fin d → ℝ} {ε : ℝ}

/-- The reference r starts at zero. At each time the same unrestricted
velocity w acts on the reference and every data channel. -/
def Bank (g : Fin d → ℝ) (ε : ℝ) (b : Fin d → Bool)
    (r : ℝ → ℝ) (y : Fin d → ℝ → ℝ) : Prop :=
  r 0 = 0 ∧ (∀ i, |y i 0 - centre (b i)| ≤ π/4) ∧
  ∀ t : ℝ, 0 ≤ t → ∃ w, HasDerivAt r w t ∧ ∀ i, ∃ v, HasDerivAt (y i) v t ∧
    |(v - w) + g i * sin (2 * (y i t - r t))| ≤ ε

theorem subtract {b : Fin d → Bool} {r : ℝ → ℝ} {y : Fin d → ℝ → ℝ}
    (h : Bank g ε b r y) (i : Fin d) :
    Prepared (g i) ε (b i) (fun t => y i t - r t) := by
  refine ⟨fun t ht => ?_,by simpa [h.1] using h.2.1 i⟩
  obtain ⟨w,hw,a⟩ := h.2.2 t ht
  obtain ⟨v,hv,noise⟩ := a i
  exact ⟨v-w,hv.sub hw,noise⟩

theorem shift {b : Fin d → Bool} {x : Fin d → ℝ → ℝ}
    (h : ∀ i, Prepared (g i) ε (b i) (x i)) {r : ℝ → ℝ}
    (start : r 0 = 0) (smooth : Differentiable ℝ r) :
    Bank g ε b r (fun i t => x i t + r t) := by
  refine ⟨start,fun i => by simpa [start] using (h i).2,fun t ht =>
    ⟨deriv r t,(smooth t).hasDerivAt,fun i => ?_⟩⟩
  obtain ⟨v,hv,noise⟩ := (h i).1 t ht
  exact ⟨_,hv.add (smooth t).hasDerivAt,by simpa using noise⟩

def ReadsWithReference (g : Fin d → ℝ) (ε : ℝ) : Prop :=
  ∀ T : ℝ, 0 ≤ T → ∃ decode : ℝ → (Fin d → ℝ) → (Fin d → Bool),
    ∀ b r y, Bank g ε b r y → decode (r T) (fun i => y i T) = b

theorem equivalence : ReadsWithReference g ε ↔ Reads g ε := by
  constructor
  · intro h T ht
    obtain ⟨decode,ok⟩ := h T ht
    refine ⟨decode 0,fun b x law => ?_⟩
    simpa using ok b _ _ (shift law (r := fun _ => 0) rfl (differentiable_const _))
  · intro h T ht
    obtain ⟨decode,ok⟩ := h T ht
    exact ⟨fun r y => decode (fun i => y i - r),fun b r y law =>
      ok b _ (subtract law)⟩

/-- At time one all the zero bits carried by a half-turn of the reference
coincide exactly with all the one bits on a stationary reference.
Both experiments have zero residual drive. -/
theorem hidden (g : Fin d → ℝ) (j : Fin d) :
    ¬ ∃ decode : (Fin d → ℝ) → (Fin d → Bool),
      ∀ b r y, Bank g 0 b r y → decode (fun i => y i 1) = b := by
  rintro ⟨decode,ok⟩
  have a := ok (fun _ => false) _ _
    (shift (fun i => witnesses (g := g i) le_rfl false)
      (r := fun t => π*t) (by simp) (by fun_prop))
  have b := ok (fun _ => true) _ _
    (shift (fun i => witnesses (g := g i) le_rfl true)
      (r := fun _ => 0) rfl (differentiable_const _))
  simp [centre] at a b
  have e := congrFun (a.symm.trans b) j
  contradiction

end
end DeepThought.LockRelative
