import TwinLaunch

namespace DeepThought.TwinHorizon
open Real TwinWindow TwinEscape TwinLaunch
noncomputable section

def Approaches (m : Motion) : Prop :=
  ∀ E : ℝ, 0 < E → ∃ T : ℝ, ∀ t ≥ T, distance m t < E

def Fits (m : Motion) (H B : ℝ) : Prop :=
  ∀ t ∈ Set.Icc (0:ℝ) H, err m ref t ≤ B

theorem approaches_ref : Approaches ref := by
  intro E hE
  refine ⟨16/E+1,?_⟩
  intro t ht
  rw [exact_gap,div_lt_iff₀ (by positivity : 0 < 1+t^2),mul_comm E]
  apply (div_lt_iff₀ hE).mp
  nlinarith [sq_nonneg (t-1)]

theorem witness (H B : ℝ) (hB : 0 < B) :
    ∃ s : Run, Fits (pair s) H B ∧ ∀ L ≥ 0, ∃ t > L, 16 < distance (pair s) t := by
  let ε := √(B/(2*exp (3*H)))
  have p : 0 < ε := by unfold ε; positivity
  obtain ⟨s,hs⟩ := launch (2+ε) (by linarith)
  refine ⟨s,?_,?_⟩
  · rintro t ⟨ht,hi⟩
    have e : err (pair s) ref 0 = 2*ε^2 := by
      simp [err,pair,ref,angle,speed,s.start,hs]
      ring
    apply (track (pair s) ref t ht).trans
    rw [e]
    calc
      _ ≤ exp (3*H)*(2*ε^2) := by gcongr
      _ = B := by
        unfold ε
        rw [Real.sq_sqrt (by positivity)]
        field_simp
  · intro L hL
    obtain ⟨t,ht,eq⟩ := returns s L hL
    refine ⟨t,ht,?_⟩
    rw [eq]
    unfold excess
    nlinarith [s.fast]

theorem ambiguous (H B : ℝ) (hH : 0 ≤ H) (hB : 0 < B) :
    (∃ m, Fits m H B ∧ Approaches m) ∧
    (∃ m, Fits m H B ∧ ¬ Approaches m) := by
  obtain ⟨s,fit,late⟩ := witness H B hB
  refine ⟨⟨ref,?_,approaches_ref⟩,pair s,fit,?_⟩
  · intro t _
    simpa [err] using hB.le
  · intro settles
    obtain ⟨T,h⟩ := settles 16 (by norm_num)
    obtain ⟨t,ht,gt⟩ := late (max H T) (le_max_of_le_left hH)
    exact gt.not_ge (h t ((le_max_right H T).trans ht.le)).le

theorem no_verdict (H B : ℝ) (hH : 0 ≤ H) (hB : 0 < B) :
    ¬ ∃ verdict : Prop, ∀ m, Fits m H B → (verdict ↔ Approaches m) := by
  obtain ⟨⟨m,hm,p⟩,⟨s,hs,q⟩⟩ := ambiguous H B hH hB
  rintro ⟨v,h⟩
  exact q ((h s hs).mp ((h m hm).mpr p))

end
end DeepThought.TwinHorizon
