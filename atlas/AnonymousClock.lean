import Mathlib
namespace DeepThought.AnonymousClock
open Finset
noncomputable section
abbrev T := AddCircle (1 : ℝ)
def project (x : ℝ) : T := ↑x
theorem covering : IsCoveringMap project :=
  (AddCircle.isAddQuotientCoveringMap_coe (1:ℝ)).isCoveringMap _ _

variable {n : ℕ}
def phases (x : Fin n → ℝ) : Fin n → T := fun i => project (x i)
def symm (f : (Fin n → T) → T) :=
  ∀ (x : Fin n → T) (σ : Equiv.Perm (Fin n)), f (x ∘ σ) = f x
def axis (i : Fin n) (j : Fin n) : ℝ := if i = j then 1 else 0

theorem angle (f : C(Fin n → T,T)) :
    ∃ g : C(Fin n → ℝ,ℝ), ∀ x, project (g x) = f (phases x) := by
  have c : Continuous (phases (n := n)) :=
    continuous_pi fun i => covering.continuous.comp (continuous_apply i)
  let F : C(Fin n → ℝ,T) := ⟨_,f.continuous.comp c⟩
  obtain ⟨a,ha⟩ := QuotientAddGroup.mk_surjective (F 0)
  obtain ⟨g,⟨_,e⟩,_⟩ := covering.existsUnique_continuousMap_lifts F 0 a ha
  exact ⟨g,fun x => congrFun e x⟩

theorem oneTurn (f : C(Fin n → T,T)) (g : C(Fin n → ℝ,ℝ))
    (h : ∀ x, project (g x) = f (phases x)) (i : Fin n) :
    ∃ k : ℤ, ∀ x, g (x + axis i) = g x + k := by
  have p (x : Fin n → ℝ) : phases (x + axis i) = phases x := by
    funext j
    simp [phases,project,axis,apply_ite]
  have z : (↑(g (axis i) - g 0) : T) = 0 := by
    rw [AddCircle.coe_sub,sub_eq_zero]
    change project _ = project _
    simpa [h] using congrArg f (p 0)
  obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff _).mp z
  rw [zsmul_eq_mul,mul_one] at hk
  have per : project (k : ℝ) = 0 := by unfold project; rw [hk]; exact z
  have eq : (fun x => g (x + axis i)) = (fun x => g x + (k : ℝ)) := by
    apply covering.eq_of_comp_eq (by fun_prop) (by fun_prop) _ 0
    · simp; linarith
    · funext x
      change project (g (x + axis i)) = (↑(g x + (k : ℝ)) : T)
      rw [AddCircle.coe_add]
      change project _ = project _ + project _
      rw [h,h,p,per,add_zero]
  exact ⟨k,congrFun eq⟩

theorem exchange (f : C(Fin n → T,T)) (s : symm f) (g : C(Fin n → ℝ,ℝ))
    (h : ∀ x, project (g x) = f (phases x)) (i j : Fin n) :
    g (axis i) = g (axis j) := by
  let σ := Equiv.swap i j
  have eq : (fun x => g (x ∘ σ)) = (fun x => g x) := by
    apply covering.eq_of_comp_eq (g.continuous.comp (continuous_pi fun r =>
      continuous_apply (σ r))) g.continuous _ 0 (by rfl)
    funext x
    change project (g (x ∘ σ)) = project (g x)
    rw [h,h]
    exact s (phases x) σ
  have a : axis j ∘ σ = axis i := by
    funext r
    have l : j = σ r ↔ i = r := by
      rw [← σ.injective.eq_iff]
      simp [σ]
    simp [axis,l]
  rw [← a]
  exact congrFun eq _

theorem winding (hn : 2 ≤ n) (f : C(Fin n → T,T)) (s : symm f)
    (g : C(Fin n → ℝ,ℝ)) (h : ∀ x, project (g x) = f (phases x)) (b : Fin n → ℝ) :
    ∃ k : ℤ, g (b + fun _ => 1) = g b + n * (k : ℝ) := by
  let i : Fin n := ⟨0,by omega⟩
  obtain ⟨k,hk⟩ := oneTurn f g h i
  have step (j : Fin n) (x : Fin n → ℝ) : g (x + axis j) = g x + k := by
    obtain ⟨l,hl⟩ := oneTurn f g h j
    have a := hk 0
    have b := hl 0
    rw [zero_add] at a b
    rw [hl]
    linarith [exchange f s g h i j]
  have total (u : Finset (Fin n)) :
      g (b + ∑ j ∈ u, axis j) = g b + u.card * (k : ℝ) := by
    induction u using Finset.induction_on with
    | empty => simp
    | @insert j u fresh ih =>
      rw [sum_insert fresh,add_comm (axis j),← add_assoc,step,ih,card_insert_of_notMem fresh]
      push_cast
      ring
  have diag : ∑ j : Fin n, axis j = fun _ => 1 := by
    funext j
    simp [axis]
  exact ⟨k,by simpa only [diag,card_univ,Fintype.card_fin] using total univ⟩

theorem fullError (hn : 2 ≤ n) (f : C(Fin n → T,T)) (s : symm f) (b : Fin n → ℝ) (r : ℝ) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, f (phases (b + fun _ => t)) - project t = project r := by
  obtain ⟨g,h⟩ := angle f
  obtain ⟨k,hk⟩ := winding hn f s g h b
  let E := fun t : ℝ => g (b + fun _ => t) - t
  have c : Continuous E := by unfold E; fun_prop
  have turn : E 1 = E 0 + n * (k : ℝ) - 1 := by
    unfold E
    rw [hk,sub_zero,show (fun _ : Fin n => (0:ℝ)) = 0 from rfl,add_zero]
  have crosses : ∃ m : ℤ, ∃ t ∈ Set.Icc (0:ℝ) 1, E t = r + m := by
    rcases le_or_gt k 0 with l|l
    · have u : E 1 ≤ E 0 - 1 := by
        rw [turn]
        linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n : (0:ℝ) ≤ n)
          (show (k : ℝ) ≤ 0 by exact_mod_cast l)]
      refine ⟨⌊E 0 - r⌋,intermediate_value_Icc' zero_le_one c.continuousOn ?_⟩
      exact ⟨by linarith [Int.lt_floor_add_one (E 0 - r)],by linarith [Int.floor_le (E 0 - r)]⟩
    · have u : E 0 + 1 ≤ E 1 := by
        rw [turn]
        have b : (2:ℝ) ≤ n := by exact_mod_cast hn
        have a : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
        nlinarith
      refine ⟨⌈E 0 - r⌉,intermediate_value_Icc zero_le_one c.continuousOn ?_⟩
      exact ⟨by linarith [Int.le_ceil (E 0 - r)],by linarith [Int.ceil_lt_add_one (E 0 - r)]⟩
  obtain ⟨m,t,ht,eq⟩ := crosses
  refine ⟨t,ht,?_⟩
  have z : project (m : ℝ) = 0 :=
    (AddCircle.coe_eq_zero_iff _).mpr ⟨m,by simp⟩
  have e := congrArg project eq
  unfold E project at e
  rw [AddCircle.coe_sub,AddCircle.coe_add] at e
  change project (g (b + fun _ => t)) - project t = project r + project (m : ℝ) at e
  rw [h,z,add_zero] at e
  exact e

theorem opposite (hn : 2 ≤ n) (f : C(Fin n → T,T)) (s : symm f) :
    ∃ x : T, dist (f (fun _ => x)) x = 1/2 := by
  obtain ⟨t,_,e⟩ := fullError hn f s 0 (1/2)
  rw [zero_add] at e
  refine ⟨project t,?_⟩
  rw [dist_eq_norm]
  change ‖f (phases (fun _ => t)) - project t‖ = _
  rw [e,project,AddCircle.norm_half_period_eq]
  norm_num
end
end DeepThought.AnonymousClock
