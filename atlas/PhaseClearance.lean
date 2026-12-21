import Mathlib
namespace DeepThought.PhaseClearance
open Set Metric
noncomputable section
variable {X : Type} [MetricSpace X]

structure Model (X : Type) [MetricSpace X] where
  F : X ≃ X
  L : ℝ
  r : ℝ
  stretch : 1 < L
  noise : 0 < r
  forward : ∀ x y, dist (F x) (F y) ≤ L * dist x y
  back : ∀ x y, dist x y ≤ L * dist (F x) (F y)
  cut : ∀ x y : X, ∀ t : ℝ, 0 ≤ t → t ≤ dist x y →
    ∃ z, dist x z = t ∧ dist z y = dist x y - t

variable (M : Model X)
structure Guard (A : Set X) : Prop where
  compact : IsCompact A
  inhabited : A.Nonempty
  holds : ∀ x ∈ A, ∀ y, dist (M.F x) y ≤ M.r → y ∈ A

def depth (A : Set X) (x : X) := infDist x Aᶜ
variable {M} {A B : Set X}

theorem inside (a : Guard M A) (x : X) (hx : x ∈ A) (out : Aᶜ.Nonempty) :
    depth A x + M.L*M.r ≤ M.L * depth A (M.F x) := by
  have lp : 0 < M.L := by linarith [M.stretch]
  rw [← div_le_iff₀' lp]
  apply (le_infDist out).mpr
  intro y hy
  have u : M.r ≤ dist (M.F x) y := le_of_not_gt fun h => hy (a.holds x hx y h.le)
  rw [dist_comm] at u
  obtain ⟨z,hz,eq⟩ := M.cut _ _ _ M.noise.le u
  have v : M.F.symm z ∈ Aᶜ := by
    intro h
    apply hy
    apply a.holds _ h
    rw [Equiv.apply_symm_apply,dist_comm,hz]
  have w := M.back x (M.F.symm z)
  rw [Equiv.apply_symm_apply,dist_comm (M.F x),eq,dist_comm y] at w
  have q : depth A x ≤ dist x (M.F.symm z) := infDist_le_dist_of_mem v
  rw [div_le_iff₀' lp]
  linarith

theorem deepest (a : Guard M A) :
    ∃ x ∈ A, Aᶜ.Nonempty → M.L*M.r ≤ (M.L-1)*depth A x := by
  obtain ⟨x,hx,h⟩ := a.compact.exists_isMaxOn a.inhabited
    (continuous_infDist_pt Aᶜ).continuousOn
  refine ⟨x,hx,fun out => ?_⟩
  have u : depth A (M.F x) ≤ depth A x :=
    h (a.holds x hx _ (by simpa using M.noise.le))
  linarith [inside a x hx out, mul_le_mul_of_nonneg_left u (show 0 ≤ M.L by linarith [M.stretch])]

theorem gap (a : Guard M A) (b : Guard M B) (dis : Disjoint A B)
    (x : X) (hx : x ∈ A) (y : X) (hy : y ∈ B) :
    2*M.r ≤ (M.L-1)*dist x y := by
  obtain ⟨⟨u,v⟩,⟨hu,hv⟩,best⟩ := (a.compact.prod b.compact).exists_isMinOn
    (a.inhabited.prod b.inhabited) (continuous_fst.dist continuous_snd).continuousOn
  have far : ∀ p ∈ A, ∀ q ∈ B, M.r ≤ dist (M.F p) q := by
    intro p hp q hq
    exact le_of_not_gt fun h => Set.disjoint_left.mp dis (a.holds p hp q h.le) hq
  have fv := b.holds v hv (M.F v) (by simpa using M.noise.le)
  obtain ⟨p,hp,d⟩ := M.cut _ _ _ M.noise.le (far u hu _ fv)
  have pa := a.holds u hu p hp.le
  have w : M.r ≤ dist (M.F v) p := le_of_not_gt fun h =>
    Set.disjoint_left.mp dis pa (b.holds v hv p h.le)
  obtain ⟨q,hq,f⟩ := M.cut _ _ _ M.noise.le w
  have qb := b.holds v hv q hq.le
  have m : dist u v ≤ dist p q := best (show (p,q) ∈ A ×ˢ B from ⟨pa,qb⟩)
  have n : dist u v ≤ dist x y := best (show (x,y) ∈ A ×ˢ B from ⟨hx,hy⟩)
  rw [dist_comm q p,dist_comm (M.F v) p,d] at f
  linarith [M.forward u v,mul_le_mul_of_nonneg_left n (sub_nonneg.mpr M.stretch.le)]

theorem addDepth (x y : X) (hx : x ∈ A) (hy : y ∈ Aᶜ)
    (c : ℝ) (bound : ∀ z ∈ A, c ≤ (M.L-1)*dist z y) :
    c + (M.L-1)*depth A x ≤ (M.L-1)*dist x y := by
  have m := sub_pos.mpr M.stretch
  have h := bound x hx
  have d : depth A x ≤ dist x y := infDist_le_dist_of_mem hy
  by_contra! bad
  let t := (dist x y - c/(M.L-1) + depth A x)/2
  have u : c/(M.L-1) ≤ dist x y := (div_le_iff₀' m).mpr h
  have v : dist x y - depth A x < c/(M.L-1) :=
    (lt_div_iff₀' m).mpr (by linarith)
  have lt : t < depth A x := by unfold t; linarith
  obtain ⟨z,e,f⟩ := M.cut x y t (by unfold t; linarith [show 0 ≤ depth A x from infDist_nonneg])
    (lt.trans_le d).le
  have hz : z ∈ A := by
    by_contra w
    have p : depth A x ≤ dist x z := infDist_le_dist_of_mem (show z ∈ Aᶜ from w)
    linarith
  have q := (div_le_iff₀' m).mpr (bound z hz)
  unfold t at *
  linarith

theorem spacing (a : Guard M A) (b : Guard M B) (dis : Disjoint A B)
    (x : X) (hx : x ∈ A) (y : X) (hy : y ∈ B)
    (cx : Aᶜ.Nonempty → M.L*M.r ≤ (M.L-1)*depth A x)
    (cy : Bᶜ.Nonempty → M.L*M.r ≤ (M.L-1)*depth B y) :
    2*(M.L+1)*M.r ≤ (M.L-1)*dist x y := by
  have u : y ∈ Aᶜ := fun h => Set.disjoint_left.mp dis h hy
  have v : x ∈ Bᶜ := fun h => Set.disjoint_left.mp dis hx h
  have l := addDepth (M := M) x y hx u (2*M.r+(M.L-1)*depth B y) (by
    intro z hz
    rw [dist_comm]
    exact addDepth y z hy (show z ∈ Bᶜ from fun h => Set.disjoint_left.mp dis hz h)
      _ (fun p hp => gap b a dis.symm p hp z hz))
  linarith [cx ⟨y,u⟩,cy ⟨x,v⟩]

variable {I : Type} [Fintype I]
theorem capacity (A : I → Set X) (a : ∀ i, Guard M (A i))
    (dis : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (d n : ℕ) (P : ℝ) (hp : 0 < P)
    (limit : (M.L-1)*P ≤ 2*(M.L+1)*M.r)
    (chart : X → Fin d → ℝ)
    (box : ∀ x j, 0 ≤ chart x j ∧ chart x j < n * P)
    (short : ∀ x y, dist x y ≤ ‖chart x - chart y‖) :
    Fintype.card I ≤ n^d := by
  choose x hx cx using fun i => deepest (a i)
  let bin : I → Fin d → Fin n := fun i j =>
    ⟨⌊chart (x i) j/P⌋₊,(Nat.floor_lt (div_nonneg (box _ _).1 hp.le)).mpr
      ((div_lt_iff₀ hp).mpr (box _ _).2)⟩
  have interval (i : I) (j : Fin d) :
      (bin i j).val * P ≤ chart (x i) j ∧
      chart (x i) j < ((bin i j).val+1:ℝ)*P :=
    ⟨(le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg (box _ _).1 hp.le)),
      (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)⟩
  have inj : Function.Injective bin := by
    intro i j e
    by_contra ne
    have t := spacing (a i) (a j) (dis i j ne) _ (hx i) _ (hx j) (cx i) (cx j)
    have u : dist (x i) (x j) < P := by
      apply lt_of_le_of_lt (short _ _)
      apply (pi_norm_lt_iff hp).mpr
      intro k
      rw [Pi.sub_apply,Real.norm_eq_abs]
      have v := interval i k
      rw [e] at v
      exact abs_lt.mpr ⟨by linarith [interval j k],by linarith [interval j k]⟩
    linarith [mul_lt_mul_of_pos_left u (sub_pos.mpr M.stretch)]
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective bin inj

variable {p : ℝ} [Fact (0 < p)] {d : ℕ}
abbrev Torus (p : ℝ) (d : ℕ) := Fin d → AddCircle p

def project (p : ℝ) (v : Fin d → ℝ) : Torus p d := fun j => ↑(v j)

theorem shrink (v : Fin d → ℝ) : ‖project p v‖ ≤ ‖v‖ := by
  have hp : 0 < p := Fact.out
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  have u := norm_le_pi_norm v i
  rw [Real.norm_eq_abs] at u
  by_cases h : |v i| ≤ |p|/2
  · exact le_trans (le_of_eq ((AddCircle.norm_coe_eq_abs_iff p hp.ne').mpr h)) u
  · exact le_trans (AddCircle.norm_le_half_period p hp.ne') ((le_of_not_ge h).trans u)

theorem liftDiff (z : Torus p d) :
    ∃ v : Fin d → ℝ, project p v = z ∧ ‖v‖ ≤ ‖z‖ := by
  have hp : 0 < p := Fact.out
  let v := fun i => (AddCircle.equivIco p (-(p/2)) (z i)).val
  have eq : project p v = z := funext fun _ => AddCircle.coe_equivIco
  refine ⟨v,eq,(pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ?_⟩
  intro i
  have h : v i ∈ Ico (-(p/2)) (-(p/2)+p) := (AddCircle.equivIco p _ (z i)).property
  have u : |v i| ≤ |p|/2 := by
    rw [abs_of_pos hp]
    exact abs_le.mpr ⟨h.1,by linarith [h.2]⟩
  rw [Real.norm_eq_abs,← (AddCircle.norm_coe_eq_abs_iff p hp.ne').mpr u]
  exact le_trans (le_of_eq (congrArg norm (congrFun eq i))) (norm_le_pi_norm z i)

theorem torusCut (x y : Torus p d) (t : ℝ) (ht : 0 ≤ t) (h : t ≤ dist x y) :
    ∃ z, dist x z = t ∧ dist z y = dist x y - t := by
  by_cases e : dist x y = 0
  · exact ⟨x,by simp; linarith,by linarith⟩
  obtain ⟨v,eq,hv⟩ := liftDiff (x-y)
  have dp := lt_of_le_of_ne dist_nonneg (Ne.symm e)
  let a := t/dist x y
  have ha : 0 ≤ a := div_nonneg ht dp.le
  have hb : 0 ≤ 1-a := sub_nonneg.mpr ((div_le_one dp).mpr h)
  let z := x - project p (a • v)
  have u : dist x z ≤ t := by
    rw [dist_eq_norm,show x - z = project p (a • v) by unfold z; abel]
    apply le_trans (shrink _)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha]
    apply le_trans (mul_le_mul_of_nonneg_left hv ha)
    rw [← dist_eq_norm]
    exact le_of_eq (div_mul_cancel₀ t e)
  have q : z-y = project p ((1-a) • v) := by
    rw [sub_smul,one_smul,show project p (v-a • v) = project p v - project p (a • v) by
      funext i; simp [project],eq]
    unfold z
    abel
  have w : dist z y ≤ dist x y - t := by
    rw [dist_eq_norm,q]
    apply le_trans (shrink _)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hb]
    apply le_trans (mul_le_mul_of_nonneg_left hv hb)
    rw [← dist_eq_norm,sub_mul,one_mul,show a * dist x y = t from div_mul_cancel₀ t e]
  exact ⟨z,by linarith [dist_triangle x z y],by linarith [dist_triangle x z y]⟩

theorem torusBound (T : Model (Torus p d)) (A : I → Set (Torus p d))
    (a : ∀ i, Guard T (A i)) (dis : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (n : ℕ) (hn : 0 < n) (limit : (T.L-1)*(p/n) ≤ 2*(T.L+1)*T.r) :
    Fintype.card I ≤ n^d := by
  have hp : 0 < p := Fact.out
  let chart := fun (x : Torus p d) i => (AddCircle.equivIco p 0 (x i)).val
  refine capacity A a dis d n (p/n) (by positivity) limit chart ?_ ?_
  · intro x i
    have h := (AddCircle.equivIco p 0 (x i)).property
    rw [mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
    simpa [chart] using h
  · intro x y
    have eq : project p (chart x - chart y) = x-y := by
      funext i
      simp [project,chart,AddCircle.coe_equivIco]
    rw [dist_eq_norm,← eq]
    exact shrink _

end
end DeepThought.PhaseClearance
