import Scaling
noncomputable section
namespace DeepThought.UniformScaling
open Scaling CurvatureTable NormalBudget PairDistance SimplexCost Filter Topology
variable {n d m : ℕ} {A ε ρ : ℝ}

theorem trim (h : Good n d A ε) (le : m ≤ n) : Good m d A ε := by
  obtain ⟨w,c,diag,off⟩ := h
  let e := Fin.castLE le
  have inj : Function.Injective e := by unfold e; exact Fin.castLE_injective _
  refine ⟨fun i => w (e i),?_,fun i => diag _,fun i j p => off _ _ (inj.ne p)⟩
  intro x y
  let f := fun i => (dot (w i) x - dot (w i) y)^2
  have l := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (Finset.univ.image e)) (f := f) (fun _ _ _ => sq_nonneg _)
  rw [Finset.sum_image inj.injOn] at l
  exact l.trans (c x y)

theorem copies (h : Good n d A ε) (nn : 0 ≤ ε) (k : ℕ) :
    Good (k*n) (k*d) A ε := by
  obtain ⟨w,c,diag,off⟩ := h
  let er : Fin k × Fin n ≃ Fin (k*n) := finProdFinEquiv
  let ec : Fin k × Fin d ≃ Fin (k*d) := finProdFinEquiv
  let part := fun (z : Vec (k*d)) (i : Fin k) (a : Fin d) => z (ec (i,a))
  let W := fun (i : Fin k × Fin n) (a : Fin (k*d)) =>
    if i.1 = (ec.symm a).1 then w i.2 (ec.symm a).2 else 0
  have readout (i : Fin k × Fin n) (x : Vec (k*d)) :
      dot (W i) x = dot (w i.2) (part x i.1) := by
    unfold dot
    rw [← Equiv.sum_comp ec,Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    simp [W,part,ite_mul]
  have eq (i j : Fin k × Fin n) : dot (W i) (W j) =
      if j.1 = i.1 then dot (w i.2) (w j.2) else 0 := by
    rw [readout]
    by_cases p : j.1 = i.1 <;> simp [dot,part,W,p]
  refine ⟨fun i => W (er.symm i),?_,?_,?_⟩
  · intro x y
    rw [← Equiv.sum_comp er,Fintype.sum_prod_type,distSq,← Equiv.sum_comp ec,
      Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply,readout]
    exact Finset.sum_le_sum (fun i _ => c (part x i) (part y i))
  · intro i
    rw [eq,ite_eq_left rfl,diag]
  · intro i j ne
    rw [eq]
    split
    · next e => exact off _ _ (fun p => ne (er.symm.injective (Prod.ext e.symm p)))
    · simpa using nn

theorem repeatTrim (w : Ready n d ρ) (lo : 0 ≤ ρ) (hi : ρ ≤ 1)
    (k : ℕ) (le : m ≤ k*n) : Realizes m (k*d+1) ρ := by
  obtain ⟨A,ε,h,p,s,a,f⟩ := w
  exact realize lo hi ⟨A,ε,trim (copies h p.le k) le,p,s,a,f⟩

theorem upper (lo : 0 ≤ ρ) (hi : ρ < 1) {η : ℝ} (tol : 0 < η) :
    ∀ᶠ m : ℕ in atTop, ∃ d : ℕ, Realizes m d ρ ∧ (d:ℝ) < (ρ^2+η)*m := by
  obtain ⟨n,d,p,h,s⟩ := stock ρ η lo hi tol 1
  obtain ⟨N,b⟩ := exists_nat_gt ((ρ^2+η)*n)
  filter_upwards [eventually_ge_atTop (N*n)] with m hm
  let k := m/n+1
  have big : N+1 ≤ k := Nat.succ_le_succ ((Nat.le_div_iff_mul_le p).mpr hm)
  have le : m ≤ k*n := by
    unfold k
    rw [Nat.add_mul,one_mul]
    have a := Nat.mod_lt m p
    have t := Nat.div_add_mod m n
    rw [Nat.mul_comm n] at t
    omega
  have sm : k*n ≤ m+n := by
    unfold k
    rw [Nat.add_mul,one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  refine ⟨k*d+1,repeatTrim h lo hi.le k le,?_⟩
  have e : (N:ℝ)+1 ≤ k := by exact_mod_cast big
  have a : (k:ℝ)*n ≤ m+n := by exact_mod_cast sm
  have b1 := mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ ρ^2+η)
  have b2 := mul_le_mul_of_nonneg_left s.le (Nat.cast_nonneg (α := ℝ) k)
  push_cast
  linarith

def admissible (n : ℕ) (ρ γ δ : ℝ) : Set ℕ :=
  {d | ∃ (a : Fin n → Vec d) (b : Word n → Vec d) (g : Fin n → Word n → Vec d),
    robust γ a b g ∧ contractive a ∧ fits δ b ∧ total g ≤ n*(2*γ-ρ*δ)}

def minimum (n : ℕ) (ρ γ δ : ℝ) := sInf (admissible n ρ γ δ)

theorem baseline (n : ℕ) {γ δ : ℝ} (hi : ρ ≤ 1) (pd : 0 < δ) (cap : δ ≤ 2*γ) :
    n ∈ admissible n ρ γ δ := by
  obtain ⟨a,b,g,ok,c,near,cost,_⟩ := SimplexCost.attain n cap
  refine ⟨a,b,g,ok,c,near,?_⟩
  rw [cost]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (mul_le_of_le_one_left pd.le hi) _)
    (Nat.cast_nonneg _)

theorem floorBound (hn : 2 ≤ n) {γ δ : ℝ} (lo : 0 ≤ ρ) (hi : ρ ≤ 1)
    (pd : 0 < δ) (cap : δ ≤ 2*γ) :
    ((n:ℝ)-1)*ρ^2 < minimum n ρ γ δ := by
  have ex : (admissible n ρ γ δ).Nonempty := ⟨n,baseline n hi pd cap⟩
  obtain ⟨a,b,g,ok,c,near,cost⟩ := Nat.sInf_mem ex
  exact RankSavings.required hn (by linarith : 0 < γ) ok c pd lo near cost

theorem uniform (lo : 0 ≤ ρ) (hi : ρ ≤ 1) {η : ℝ} (tol : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ γ δ : ℝ, 0 < δ → δ ≤ 2*γ →
      |(minimum n ρ γ δ : ℝ)/n - ρ^2| < η := by
  have up : ∀ᶠ n : ℕ in atTop, ∀ γ δ : ℝ, 0 < δ → δ ≤ 2*γ →
      (minimum n ρ γ δ : ℝ) < (ρ^2+η)*n := by
    rcases hi.eq_or_lt with e|e
    · filter_upwards [eventually_ge_atTop 1] with n hn γ δ pd cap
      have a : minimum n ρ γ δ ≤ n := Nat.sInf_le (baseline n hi pd cap)
      have b : (minimum n ρ γ δ : ℝ) ≤ n := by exact_mod_cast a
      have p : (0:ℝ) < n := by exact_mod_cast hn
      rw [e] at *
      nlinarith
    · filter_upwards [upper lo e tol] with n h γ δ pd cap
      obtain ⟨d,ok,cost⟩ := h
      have a : d ∈ admissible n ρ γ δ := ok γ δ pd.le cap
      exact lt_of_le_of_lt (by exact_mod_cast (Nat.sInf_le a : minimum n ρ γ δ ≤ d)) cost
  obtain ⟨N,hN⟩ := exists_nat_gt (ρ^2/η)
  filter_upwards [up,eventually_ge_atTop N,eventually_ge_atTop 2] with n u h hn γ δ pd cap
  have p : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have k : ρ^2 < n*η := (div_lt_iff₀ tol).mp (hN.trans_le (by exact_mod_cast h))
  rw [abs_lt,lt_sub_iff_add_lt,lt_div_iff₀ p,sub_lt_iff_lt_add,div_lt_iff₀ p]
  constructor
  · linarith [floorBound hn lo hi pd cap]
  · linarith [u γ δ pd cap]

theorem limitRatio (lo : 0 ≤ ρ) (hi : ρ ≤ 1) (γ δ : ℕ → ℝ)
    (pd : ∀ n, 0 < δ n) (cap : ∀ n, δ n ≤ 2*γ n) :
    Tendsto (fun n : ℕ => (minimum n ρ (γ n) (δ n) : ℝ)/n) atTop (𝓝 (ρ^2)) := by
  apply Metric.tendsto_nhds.mpr
  intro η tol
  filter_upwards [uniform lo hi tol] with n h
  rw [Real.dist_eq]
  exact h _ _ (pd n) (cap n)

theorem atZero (hn : 0 < n) (ρ : ℝ) {γ : ℝ} (pos : 0 < γ) :
    minimum n ρ γ 0 = 1 := by
  obtain ⟨a,b,g,ok,c,near,cost⟩ := SimplexCost.collapsed n pos
  have good : 1 ∈ admissible n ρ γ 0 :=
    ⟨a,b,g,ok,c,near,by rw [mul_zero,cost]⟩
  refine le_antisymm (Nat.sInf_le good) ?_
  have sat : minimum n ρ γ 0 ∈ admissible n ρ γ 0 := Nat.sInf_mem ⟨1,good⟩
  by_contra! bad
  rw [show minimum n ρ γ 0 = 0 by omega] at sat
  obtain ⟨u,v,h,r,_⟩ := sat
  have k := r ⟨0,hn⟩ (fun _ => true)
  simp [gauss,dot] at k
  linarith

theorem zeroLimit (ρ : ℝ) (γ : ℕ → ℝ) (pos : ∀ n, 0 < γ n) :
    Tendsto (fun n : ℕ => (minimum n ρ (γ n) 0 : ℝ)/n) atTop (𝓝 0) := by
  apply tendsto_one_div_atTop_nhds_zero_nat.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp [atZero hn ρ (pos n)]

end DeepThought.UniformScaling
