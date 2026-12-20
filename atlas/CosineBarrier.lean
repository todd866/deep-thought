import PhaseFeedback
import PhaseKernel
noncomputable section
namespace DeepThought.CosineBarrier
open PhaseRank PhaseFeedback Real
variable {n : ℕ}

def angle (t : ℝ) (i : Fin n) := (1-2*min 1 (max 0 (t-i.val)))*(π/2)
def walk (n : ℕ) (t : ℝ) : Torus n := fun i => Circle.exp (angle t i)
def back (n : ℕ) (t : ℝ) : Torus n := fun i => Circle.exp (-angle t i)

theorem same (n : ℕ) (t : ℝ) :
    first n (coords (walk n t)) = first n (coords (back n t)) := by
  funext i
  change (Circle.exp (angle t i) : ℂ).re = (Circle.exp (-angle t i) : ℂ).re
  have a (x : ℝ) : (Circle.exp x : ℂ).re = Real.cos x := by simp [Circle.coe_exp,Complex.exp_re]
  rw [a,a,Real.cos_neg]

theorem ends (n : ℕ) : walk n n = back n 0 ∧ back n n = walk n 0 := by
  have e (i : Fin n) : angle n i = -angle 0 i := by
    have a : (i.val:ℝ)+1 ≤ n := by exact_mod_cast i.isLt
    have b : (0:ℝ) ≤ i.val := by positivity
    unfold angle
    rw [max_eq_right (by linarith : (0:ℝ) ≤ n-i.val),min_eq_left (by linarith),
      max_eq_left (by linarith : (0:ℝ)-i.val ≤ 0),min_eq_right (by norm_num)]
    ring
  constructor <;> funext i <;> simp only [walk,back,e,neg_neg]

theorem opposite (t : ℝ) (i : Fin n) (h : i.val ≠ ⌊t⌋₊) :
    walk n t i = -back n t i := by
  have a : angle t i = π/2 ∨ angle t i = -(π/2) := by
    by_cases b : t ≤ i.val
    · left
      unfold angle
      rw [max_eq_left (by linarith : t-i.val ≤ 0), min_eq_right (by norm_num)]
      ring
    · have u : (i.val:ℝ)+1 ≤ t := by
        have f := Nat.le_floor (le_of_not_ge b)
        have k : i.val + 1 ≤ ⌊t⌋₊ := by omega
        have p : (i.val:ℝ)+1 ≤ ⌊t⌋₊ := by exact_mod_cast k
        exact p.trans (Nat.floor_le (by linarith))
      right
      unfold angle
      rw [max_eq_right (by linarith : 0 ≤ t-i.val), min_eq_left (by linarith)]
      ring
  apply Circle.ext
  rcases a with a|a <;>
    simp [walk,back,a,Circle.coe_neg,Circle.coe_exp,Complex.exp_mul_I]

theorem hidden (F : Torus n → ℝ) (hf : Continuous F) :
    ∃ u v : Torus n, first n (coords u) = first n (coords v) ∧ F u = F v ∧
      ∃ s : Finset (Fin n), n ≤ s.card+1 ∧ ∀ i ∈ s, u i = -v i := by
  let g := fun t => F (walk n t) - F (back n t)
  have c : Continuous g := by unfold g walk back angle; fun_prop
  have e : g n = -g 0 := by simp [g,(ends n).1,(ends n).2]
  have hit : ∃ t, g t = 0 := by
    rcases le_total 0 (g 0) with l|l
    · obtain ⟨t,_,z⟩ := intermediate_value_Icc' (Nat.cast_nonneg n) c.continuousOn
        (show (0:ℝ) ∈ Set.Icc (g n) (g 0) from ⟨by linarith,l⟩)
      exact ⟨t,z⟩
    · obtain ⟨t,_,z⟩ := intermediate_value_Icc (Nat.cast_nonneg n) c.continuousOn
        (show (0:ℝ) ∈ Set.Icc (g 0) (g n) from ⟨l,by linarith⟩)
      exact ⟨t,z⟩
  obtain ⟨t,z⟩ := hit
  refine ⟨walk n t,back n t,same n t,sub_eq_zero.mp z,?_⟩
  by_cases k : ⌊t⌋₊ < n
  · let j : Fin n := ⟨⌊t⌋₊,k⟩
    refine ⟨Finset.univ.erase j,?_,fun i hi => opposite t i (fun eq =>
      (Finset.mem_erase.mp hi).1 (Fin.ext eq))⟩
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
    omega
  · exact ⟨Finset.univ,by simp,fun i _ => opposite t i (by omega)⟩

theorem distinct {u v : Torus n} {s : Finset (Fin n)}
    (big : n ≤ s.card+1) (opp : ∀ i ∈ s, u i = -v i) (hn : 2 ≤ n) : u ≠ v := by
  intro e
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have h := opp i hi
  rw [e] at h
  have b := congrArg (fun z : Circle => (z : ℂ)) h
  simp only [Circle.coe_neg] at b
  exact Circle.coe_ne_zero _ (by linear_combination (norm := ring) b / 2)

theorem discontinuous (hn : 2 ≤ n) :
    ¬ Continuous (fun u : Torus n => (record u).2) := by
  intro c
  obtain ⟨u,v,e,h,s,l,o⟩ := hidden _ c
  exact distinct l o hn (exactRead n (Prod.ext e h))

theorem sharp (hn : 0 < n) :
    ∃ F : Torus n → ℝ, Continuous F ∧ ∀ u v : Torus n,
      first n (coords u) = first n (coords v) → F u = F v →
      ∀ s : Finset (Fin n), (∀ i ∈ s, u i = -v i) → s.card ≤ n-1 := by
  let j : Fin n := ⟨0,hn⟩
  refine ⟨fun u => (u j : ℂ).im,by fun_prop,fun u v a b s o => ?_⟩
  have e : u j = v j := Circle.ext (Complex.ext (congrFun a j) b)
  have sub : s ⊆ Finset.univ.erase j := by
    intro i hi
    refine Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩
    intro h
    subst i
    have r := o j hi
    rw [e] at r
    have q := congrArg (fun z : Circle => (z : ℂ)) r
    simp only [Circle.coe_neg] at q
    exact Circle.coe_ne_zero _ (by linear_combination (norm := ring) q / 2)
  have bound := Finset.card_le_card sub
  rwa [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin] at bound

end DeepThought.CosineBarrier
