import PolyPhase
import BasicResults.BorsukUlam

namespace DeepThought.FullPhase
open PhaseRank PhaseFeedback PolyPhase
variable {k n : ℕ}

theorem antipodal (k : ℕ) : BU k := by
  intro f hf
  let V := Fin (k+1) → ℝ
  let ext : V → Fin k → ℝ := fun x => if h : x ≠ 0 then f ⟨x,h⟩ else 0
  let S := Metric.sphere (0 : V) 1
  have nz (x : V) (hx : x ∈ S) : x ≠ 0 := by
    intro e
    simp [S,e] at hx
  have ce : ContinuousOn ext S := by
    rw [continuousOn_iff_continuous_domRestrict]
    let toDir : S → Dir k := fun x => ⟨x.val,nz _ x.property⟩
    have e : S.domRestrict ext = f ∘ toDir := by
      funext x
      simp [Set.domRestrict,ext,toDir,nz _ x.property]
    rw [e]
    exact hf.comp (continuous_subtype_val.subtype_mk _)
  have cn : ContinuousOn (fun x : V => ext (-x)) S := by
    apply ce.comp continuous_neg.continuousOn
    intro x hx
    simpa [S,Metric.mem_sphere,dist_zero_right] using hx
  let g : V → Fin k → ℝ := fun x => ext x - ext (-x)
  have odd : Function.Odd g := by intro x; simp [g]
  obtain ⟨x,hx,e⟩ := borsukUlam_pi (Nat.lt_succ_self k) g (ce.sub cn) odd
  have a := nz x hx
  refine ⟨⟨x,a⟩,?_⟩
  simpa [g,ext,a,neg_ne_zero.mpr a,PolyPhase.flip,sub_eq_zero] using e

theorem hidden (h : k < n) (F : Torus n → Fin k → ℝ) (hf : Continuous F) :
    ∃ u v : Torus n, first n (coords u) = first n (coords v) ∧ F u = F v ∧
      ∃ s : Finset (Fin n), n ≤ s.card+k ∧ ∀ i ∈ s, u i = -v i :=
  PolyPhase.hidden h (antipodal k) F hf

/-- Largest simultaneous reversal count guaranteed against every continuous observer. -/
def guarantee (n k m : ℕ) : Prop :=
  ∀ F : Torus n → Fin k → ℝ, Continuous F →
    ∃ u v : Torus n, first n (coords u) = first n (coords v) ∧ F u = F v ∧
      ∃ s : Finset (Fin n), m ≤ s.card ∧ ∀ i ∈ s, u i = -v i

theorem exactCount (h : k ≤ n) (m : ℕ) : guarantee n k m ↔ m ≤ n-k := by
  constructor
  · intro g
    obtain ⟨F,c,b⟩ := PolyPhase.sharp h
    obtain ⟨u,v,a,e,s,l,o⟩ := g F c
    exact l.trans (b u v a e s o)
  intro l F c
  rcases lt_or_eq_of_le h with a|a
  · obtain ⟨u,v,b,e,s,t,o⟩ := hidden a F c
    exact ⟨u,v,b,e,s,by omega,o⟩
  · exact ⟨1,1,rfl,rfl,∅,by simp; omega,by simp⟩

end DeepThought.FullPhase
