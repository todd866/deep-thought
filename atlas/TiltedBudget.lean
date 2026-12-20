import StrictBudget
noncomputable section
namespace DeepThought.TiltedBudget
open CurvatureTable NormalBudget PairDistance SimplexCost ContextEnergy DimensionGap StrictBudget
variable {n d : ℕ} {γ δ w s t : ℝ} {u : Fin n → Vec d} {v : Word n → Vec d}
  {h : Fin n → Word n → Vec d}

def gain (n d : ℕ) (δ t : ℝ) := ((n:ℝ)-d)*t^2 - n*(t-δ)^2

theorem fromAverage (hn : 4 ≤ n) (pos : 0 < γ) (ok : robust γ u v h) (c : contractive u)
    (hd : d < n) (avg : n*(γ-δ) ≤ ∑ i, P u v i i) (pw : 0 ≤ w)
    (pt : 0 < t) (cap : t ≤ γ+w/2) (hi : t ≤ 2*γ) :
    value n γ (γ-δ) w + gain n d δ t < objective w v h := by
  let z := γ-t
  have big : (4:ℝ) ≤ n := by exact_mod_cast hn
  have p : 0 ≤ (n:ℝ)*γ^2 - 2*γ*(γ-z) := by
    unfold z
    nlinarith [mul_le_mul_of_nonneg_right big (sq_nonneg γ),
      mul_le_mul_of_nonneg_left hi pos.le]
  have a := rankError u v p
  have b := Finset.sum_le_sum (s := Finset.univ) (fun i _ => rowBound pos ok c pw z i)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at b
  have paid := mul_le_mul_of_nonneg_left avg
    (show 0 ≤ 2*z+w by unfold z; linarith)
  have r : value n γ z w + error γ z u v +
      (2*z+w)*((∑ i, P u v i i) - n*z) ≤ objective w v h := by
    unfold value error objective total
    linarith
  have ident : value n γ (γ-δ) w + gain n d δ t =
      value n γ z w + ((n:ℝ)-d)*(γ-z)^2 + (2*z+w)*(n*(γ-δ)-n*z) := by
    unfold value gain z
    ring
  rw [ident]
  by_contra! l
  have eq := tightAt (s:=z) pos ok c pw (by linarith)
  linarith [strictError pos ok hd (show z < γ by unfold z; linarith) eq]

theorem tilted (hn : 4 ≤ n) (pos : 0 < γ) (ok : robust γ u v h) (c : contractive u)
    (hd : d < n) (lo : 0 ≤ δ) (near : fits δ v) (pw : 0 ≤ w)
    (pt : 0 < t) (cap : t ≤ γ+w/2) (hi : t ≤ 2*γ) :
    value n γ (γ-δ) w + gain n d δ t < objective w v h := by
  exact fromAverage hn pos ok c hd (average (by omega) ok c lo near) pw pt cap hi

theorem best (pd : 0 < d) (cap : t ≤ s) :
    gain n d δ t ≤ gain n d δ (min s (n*δ/d)) := by
  have p : (0:ℝ) < d := by exact_mod_cast pd
  unfold gain
  rcases le_total s (n*δ/d) with l|l
  · rw [min_eq_left l]
    nlinarith [mul_nonneg (sub_nonneg.mpr cap) (sub_nonneg.mpr ((le_div_iff₀ p).mp l)),
      mul_nonneg p.le (sq_nonneg (s-t))]
  · rw [min_eq_right l]
    have e : (n:ℝ)*δ/d*d = n*δ := div_mul_cancel₀ _ p.ne'
    nlinarith [mul_nonneg p.le (sq_nonneg (n*δ/d-t)),congrArg (· * t) e,
      congrArg (· * ((n:ℝ)*δ/d)) e]

theorem inverse (hn : 4 ≤ n) (pos : 0 < γ) (ok : robust γ u v h) (c : contractive u)
    (hd : d < n) (pd : 0 < d) (lo : 0 < δ) (near : fits δ v) (pw : 0 ≤ w)
    (cap : (n:ℝ)*δ/d ≤ γ+w/2) (hi : (n:ℝ)*δ/d ≤ 2*γ) :
    ((n:ℝ)*δ)^2 < d*(objective w v h - value n γ (γ-δ) w + n*δ^2) := by
  have p : (0:ℝ) < d := by exact_mod_cast pd
  have np : 0 < n := by omega
  have a := tilted hn pos ok c hd lo.le near pw (by positivity) cap hi
  have iden : (d:ℝ)*(gain n d δ (n*δ/d) + n*δ^2) = ((n:ℝ)*δ)^2 := by
    unfold gain
    field_simp
    ring
  rw [← iden]
  exact mul_lt_mul_of_pos_left (by linarith) p

theorem budget {B : ℝ} (hn : 4 ≤ n) (pos : 0 < γ)
    (feas : d ∈ feasible n γ δ w B) (hd : d < n) (lo : 0 ≤ δ) (pw : 0 ≤ w)
    (pt : 0 < t) (cap : t ≤ γ+w/2) (hi : t ≤ 2*γ) :
    value n γ (γ-δ) w + gain n d δ t < B := by
  obtain ⟨a,b,g,ok,c,f,z⟩ := feas
  exact lt_of_lt_of_le (tilted hn pos ok c hd lo f pw pt cap hi) z

theorem fiveHundred (hd : d ∈ feasible 1000 1 (1/2) 1 1001000) : 501 ≤ d := by
  by_contra! l
  have r := budget (t:=1) (by decide) (by norm_num) hd (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [value,gain] at r
  have small : (d:ℝ) ≤ 500 := by exact_mod_cast (show d ≤ 500 by omega)
  linarith

end DeepThought.TiltedBudget
