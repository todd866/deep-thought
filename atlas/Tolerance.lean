import UniformScaling
noncomputable section
namespace DeepThought.Tolerance
open CurvatureTable NormalBudget PairDistance SimplexCost UniformScaling Filter Topology
variable {n : ℕ} {γ δ ρ τ : ℝ}

def allowed (n : ℕ) (ρ γ δ τ : ℝ) : Set ℕ :=
  {d | ∃ (a : Fin n → Vec d) (b : Word n → Vec d) (g : Fin n → Word n → Vec d),
    robust γ a b g ∧ contractive a ∧ fits δ b ∧ total g ≤ n*(2*γ-ρ*δ)+τ}

def dim (n : ℕ) (ρ γ δ τ : ℝ) := sInf (allowed n ρ γ δ τ)

def target (n : ℕ) (ρ δ τ : ℝ) := max 0 (ρ-τ/(n*δ))

theorem one (hn : 0 < n) (pos : 0 < γ) (small : n*ρ*δ ≤ τ) :
    dim n ρ γ δ τ = 1 := by
  obtain ⟨a,b,g,ok,c,near,cost⟩ := SimplexCost.collapsed n pos
  have fit : fits δ b := by
    intro i j p
    linarith [near i j p,sq_nonneg δ]
  have good : 1 ∈ allowed n ρ γ δ τ := ⟨a,b,g,ok,c,fit,by linarith⟩
  refine le_antisymm (Nat.sInf_le good) ?_
  have sat : dim n ρ γ δ τ ∈ allowed n ρ γ δ τ := Nat.sInf_mem ⟨1,good⟩
  by_contra! bad
  rw [show dim n ρ γ δ τ = 0 by omega] at sat
  obtain ⟨u,v,h,r,_⟩ := sat
  have k := r ⟨0,hn⟩ (fun _ => true)
  simp [gauss,dot] at k
  linarith

theorem reduce (hn : 0 < n) (pos : 0 < γ) (pd : 0 < δ) :
    dim n ρ γ δ τ = minimum n (target n ρ δ τ) γ δ := by
  have np : (0:ℝ) < n := by exact_mod_cast hn
  have p : (0:ℝ) < n*δ := by positivity
  rcases le_total (n*ρ*δ) τ with h|h
  · have e : target n ρ δ τ = 0 := max_eq_left (sub_nonpos.mpr
      ((le_div_iff₀ p).mpr (by linarith)))
    rw [e,one hn pos h]
    have k := one (n := n) (ρ := 0) (δ := δ) (τ := 0) hn pos (by simp)
    simpa [dim,allowed,minimum,admissible] using k.symm
  · have e : target n ρ δ τ = ρ-τ/(n*δ) := max_eq_right (sub_nonneg.mpr
      ((div_le_iff₀ p).mpr (by linarith)))
    have eq : n*(2*γ-target n ρ δ τ*δ) = n*(2*γ-ρ*δ)+τ := by
      rw [e]
      field_simp
      ring
    simp only [dim,allowed,minimum,admissible,eq]

theorem monotone (n : ℕ) (pd : 0 < δ) (cap : δ ≤ 2*γ) {r s : ℝ} (le : r ≤ s)
    (hi : s ≤ 1) : minimum n r γ δ ≤ minimum n s γ δ := by
  have ok : minimum n s γ δ ∈ admissible n s γ δ :=
    Nat.sInf_mem ⟨n,baseline n hi pd cap⟩
  obtain ⟨a,b,g,h,c,f,t⟩ := ok
  apply Nat.sInf_le
  exact ⟨a,b,g,h,c,f,t.trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (mul_le_mul_of_nonneg_right le pd.le) _) (Nat.cast_nonneg _))⟩

theorem errorLaw {η : ℝ} (tol : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ γ δ ρ τ : ℝ, 0 < δ → δ ≤ 2*γ → ρ ≤ 1 → 0 ≤ τ →
      |(dim n ρ γ δ τ : ℝ)/n - (target n ρ δ τ)^2| < η := by
  obtain ⟨k,hk⟩ := exists_nat_gt (4/η)
  have kp : (0:ℝ) < k := lt_trans (by positivity) hk
  let grid (i : Fin (k+1)) : ℝ := i.val/(k:ℝ)
  have all : ∀ᶠ n : ℕ in atTop, ∀ i : Fin (k+1), ∀ γ δ : ℝ, 0 < δ → δ ≤ 2*γ →
      |(minimum n (grid i) γ δ : ℝ)/n - (grid i)^2| < η/2 := by
    apply eventually_all.mpr
    intro i
    apply uniform _ _ (by positivity)
    · unfold grid; positivity
    · unfold grid
      rw [div_le_iff₀ kp,one_mul]
      exact_mod_cast Nat.le_of_lt_succ i.isLt
  filter_upwards [all,eventually_ge_atTop 2,eventually_ge_atTop k] with n H hn big γ δ ρ τ pd cap hi nt
  have np : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [reduce (by omega) (by linarith : 0 < γ) pd]
  let r := target n ρ δ τ
  have lo : 0 ≤ r := le_max_left _ _
  have top : r ≤ 1 := max_le zero_le_one (by
    exact (sub_le_self _ (by positivity)).trans hi)
  have bound : ⌈r*k⌉₊ ≤ k := Nat.ceil_le.mpr (mul_le_of_le_one_left kp.le top)
  let i : Fin (k+1) := ⟨_,Nat.lt_succ_of_le bound⟩
  have ge : r ≤ grid i := (le_div_iff₀ kp).mpr (Nat.le_ceil _)
  have le : grid i ≤ 1 := (div_le_iff₀ kp).mpr (by rw [one_mul]; exact_mod_cast bound)
  have ne : grid i - r < η/4 := by
    have a : (i.val:ℝ) < r*k+1 := Nat.ceil_lt_add_one (by positivity)
    have b := (div_lt_iff₀ tol).mp hk
    unfold grid
    rw [sub_lt_iff_lt_add,div_lt_iff₀ kp]
    linarith
  have close : (grid i)^2 - r^2 < η/2 := by
    nlinarith [mul_le_mul_of_nonneg_left (show grid i + r ≤ 2 by linarith) (sub_nonneg.mpr ge)]
  have u := (abs_lt.mp (H i γ δ pd cap)).2
  have a := monotone n pd cap ge le
  have b : (minimum n r γ δ : ℝ)/n ≤ (minimum n (grid i) γ δ : ℝ)/n :=
    div_le_div_of_nonneg_right (by exact_mod_cast a) np.le
  change |(minimum n r γ δ : ℝ)/n-r^2| < η
  rw [abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt,lt_div_iff₀ np]
    have t : (4:ℝ) < n*η := (div_lt_iff₀ tol).mp (hk.trans_le (by exact_mod_cast big))
    nlinarith [floorBound hn lo top pd cap]
  · linarith

end DeepThought.Tolerance
