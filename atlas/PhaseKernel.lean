import PhaseRank
noncomputable section
namespace DeepThought.PhaseKernel
open PhaseRank Complex
variable {n m : ℕ}

def sat (x : Space n) := Finset.univ.filter fun i => ‖x i‖ = 1

theorem flexible (L : Space n →ₗ[ℝ] (Fin m → ℝ)) (s : Finset (Fin n))
    (h : m + 2*s.card < 2*n) :
    ∃ y : Space n, y ≠ 0 ∧ L y = 0 ∧ ∀ i ∈ s, y i = 0 := by
  let R : Space n →ₗ[ℝ] (↥s → ℂ) := {
    toFun := fun x i => x i.val
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  have no : ¬ Function.Injective (L.prod R) := by
    intro inj
    have a := LinearMap.finrank_le_finrank_of_injective inj
    rw [dimension,Module.finrank_prod,Module.finrank_pi,Fintype.card_fin] at a
    simp [Module.finrank_pi_fintype,finrank_real_complex] at a
    omega
  obtain ⟨x,y,e,ne⟩ := Function.not_injective_iff.mp no
  have z : (L.prod R) (x-y) = 0 := by rw [map_sub,e,sub_self]
  exact ⟨x-y,sub_ne_zero.mpr ne,congrArg Prod.fst z,
    fun i hi => congrFun (congrArg Prod.snd z) ⟨i,hi⟩⟩

theorem extend (x y : Space n) (hx : ∀ i, ‖x i‖ ≤ 1) (hy : y ≠ 0)
    (fixed : ∀ i ∈ sat x, y i = 0) :
    ∃ t : ℝ, (∀ i, ‖(x+t • y) i‖ ≤ 1) ∧ (sat x).card < (sat (x+t • y)).card := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hy
  let _ : Nonempty (Fin n) := ⟨j⟩
  let u : Space n := fun i => if i ∈ sat x then 0 else x i
  have hu (i) : ‖u i‖ < 1 := by
    unfold u
    split
    · simp
    · next e => exact lt_of_le_of_ne (hx i) (by simpa [sat] using e)
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ (fun i => ‖u i‖) Finset.univ_nonempty
  have small : ‖u‖ < 1 := lt_of_le_of_lt
    ((pi_norm_le_iff_of_nonneg (norm_nonneg (u k))).mpr fun i => hk i (Finset.mem_univ _)) (hu k)
  let T := 2 / ‖y‖
  have p := norm_pos_iff.mpr hy
  have tp : 0 < T := by unfold T; positivity
  have big : 1 ≤ ‖u + T • y‖ := by
    have a : ‖T • y‖ = 2 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos tp]
      exact div_mul_cancel₀ _ p.ne'
    have b := norm_sub_le (u+T • y) u
    rw [add_sub_cancel_left] at b
    linarith
  obtain ⟨t,_,eq⟩ := intermediate_value_Icc tp.le
    (show ContinuousOn (fun t : ℝ => ‖u+t • y‖) _ by fun_prop)
    (show (1:ℝ) ∈ Set.Icc ‖u+(0:ℝ) • y‖ ‖u+T • y‖ from ⟨by simpa using small.le,big⟩)
  change ‖u+t • y‖ = 1 at eq
  have le := (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).mp eq.le
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => ‖(u+t • y) i‖) Finset.univ_nonempty
  have hit : ‖(u+t • y) i‖ = 1 := le_antisymm (le i) (eq ▸
    (pi_norm_le_iff_of_nonneg (norm_nonneg ((u+t • y) i))).mpr fun k => hi k (Finset.mem_univ _))
  have fresh : i ∉ sat x := by
    intro h
    simp [u,h,fixed i h] at hit
  refine ⟨t,fun k => ?_,Finset.card_lt_card ⟨?_,?_⟩⟩
  · by_cases h : k ∈ sat x
    · simpa [fixed k h] using hx k
    · simpa [u,h] using le k
  · intro k h
    have a : ‖x k‖ = 1 := (Finset.mem_filter.mp h).2
    simp [sat,fixed k h,a]
  · intro sub
    apply fresh
    apply sub
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [u,fresh] using hit⟩

theorem many (L : Space n →ₗ[ℝ] (Fin m → ℝ)) :
    ∃ u v : Torus n, ∃ s : Finset (Fin n), L (coords u) = L (coords v) ∧
    n ≤ m/2+s.card ∧ ∀ i ∈ s, u i = -v i := by
  classical
  let sets := Finset.univ.filter fun s : Finset (Fin n) =>
    ∃ x : Space n, L x = 0 ∧ (∀ i, ‖x i‖ ≤ 1) ∧ sat x = s
  have start : sets.Nonempty :=
    ⟨sat 0,Finset.mem_filter.mpr ⟨Finset.mem_univ _,0,map_zero L,by simp,rfl⟩⟩
  obtain ⟨s,mem,best⟩ := Finset.exists_max_image sets Finset.card start
  obtain ⟨x,z,hx,rfl⟩ := (Finset.mem_filter.mp mem).2
  have count : n ≤ m/2+(sat x).card := by
    by_contra! h
    obtain ⟨y,ne,ly,fixed⟩ := flexible L (sat x) (by omega)
    obtain ⟨t,b,c⟩ := extend x y hx ne fixed
    exact c.not_ge (best _ (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,x+t • y,by simp [z,ly],b,rfl⟩))
  choose u v eq opp using fun i => chord (x i) (hx i)
  refine ⟨u,v,sat x,?_,count,fun i hi => opp i (Finset.mem_filter.mp hi).2⟩
  have diff : coords u - coords v = (2:ℝ) • x := by
    funext i
    simpa [coords,real_smul] using eq i
  rw [← sub_eq_zero,← map_sub,diff,map_smul,z,smul_zero]

def gap (u v : Torus n) := ∑ i, ‖(u i : ℂ) - (v i : ℂ)‖^2
def err (x y : Fin m → ℝ) := ∑ i, (x i - y i)^2

theorem distance (L : Space n →ₗ[ℝ] (Fin m → ℝ)) :
    ∃ u v : Torus n, L (coords u) = L (coords v) ∧ 4*((n-m/2 : ℕ) : ℝ) ≤ gap u v := by
  obtain ⟨u,v,s,eq,h,opp⟩ := many L
  refine ⟨u,v,eq,?_⟩
  have a : (n-m/2 : ℕ) ≤ s.card := by omega
  have b (i : Fin n) (hi : i ∈ s) : ‖(u i : ℂ) - (v i : ℂ)‖^2 = 4 := by
    rw [opp i hi,Circle.coe_neg,neg_sub_left,← two_mul]
    norm_num [norm_mul]
  unfold gap
  calc
    _ ≤ 4*(s.card : ℝ) := by gcongr
    _ = ∑ i ∈ s, ‖(u i : ℂ) - (v i : ℂ)‖^2 := by
      rw [Finset.sum_congr rfl b,Finset.sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)

theorem nonlinear (F : Torus n → Fin m → ℝ) (L : Space n →ₗ[ℝ] (Fin m → ℝ))
    (offset : Fin m → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (stable : ∀ u v, c * gap u v ≤ err (F u) (F v)) :
    ∃ u, c*((n-m/2 : ℕ) : ℝ) ≤ err (F u) (L (coords u)+offset) := by
  obtain ⟨u,v,eq,h⟩ := distance L
  have mid (x y z : Fin m → ℝ) : err x y ≤ 2*err x z + 2*err y z := by
    unfold err
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    linarith [sq_nonneg (x i + y i - 2*z i)]
  by_contra! bad
  have t := bad u
  rw [eq] at t
  linarith [bad v,mid (F u) (F v) (L (coords v)+offset),stable u v,mul_le_mul_of_nonneg_left h hc]

theorem sharp (n m : ℕ) :
    ∃ L : Space n →ₗ[ℝ] (Fin m → ℝ), ∀ u v : Torus n, ∀ s : Finset (Fin n),
      L (coords u) = L (coords v) → (∀ i ∈ s, u i = -v i) → s.card ≤ n-m/2 := by
  let k := min n (m/2)
  let idx : Fin k → Fin n := Fin.castLE (min_le_left _ _)
  let R : Space n →ₗ[ℝ] Space k := {
    toFun := fun x i => x (idx i)
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  let E : Space k ≃ₗ[ℝ] (Fin (2*k) → ℝ) := LinearEquiv.ofFinrankEq _ _
    (by rw [dimension,Module.finrank_pi,Fintype.card_fin])
  let pad : (Fin (2*k) → ℝ) →ₗ[ℝ] (Fin m → ℝ) := {
    toFun := fun x i => if h : i.val < 2*k then x ⟨i.val,h⟩ else 0
    map_add' := by intro x y; funext i; simp only [Pi.add_apply]; split <;> simp
    map_smul' := by intro c x; funext i; simp only [Pi.smul_apply]; split <;> simp }
  have inj : Function.Injective pad := by
    intro x y e
    funext i
    have b : 2*k ≤ m := by unfold k; omega
    simpa [pad,i.isLt] using congrFun e (Fin.castLE b i)
  refine ⟨pad.comp (E.toLinearMap.comp R),fun u v s e opp => ?_⟩
  have r : R (coords u) = R (coords v) := E.injective (inj e)
  have dis : Disjoint (Finset.univ.image idx) s := by
    rw [Finset.disjoint_left]
    intro i hi h
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    have q : u (idx j) = v (idx j) := Circle.ext (congrFun r j)
    have a := opp _ h
    rw [q] at a
    have b := congrArg (fun z : Circle => (z : ℂ)) a
    simp only [Circle.coe_neg] at b
    have z : (v (idx j) : ℂ) = 0 := by linear_combination (norm := ring) b / 2
    exact (Circle.coe_ne_zero _) z
  have c := Finset.card_le_univ ((Finset.univ.image idx) ∪ s)
  have idxInj : Function.Injective idx := by intro i j e; exact Fin.ext (congrArg (fun x : Fin n => x.val) e)
  rw [Finset.card_union_of_disjoint dis,Finset.card_image_of_injective _ idxInj,
    Finset.card_univ,Fintype.card_fin,Fintype.card_fin] at c
  unfold k at c
  omega

end DeepThought.PhaseKernel
