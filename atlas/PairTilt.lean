import TiltedBudget
import RankSavings
noncomputable section
namespace DeepThought.PairTilt
open CurvatureTable NormalBudget PairDistance SimplexCost ContextEnergy DimensionGap StrictBudget
variable {n d : ℕ} {γ δ w ρ t B : ℝ} {u : Fin n → Vec d} {v : Word n → Vec d}
  {h : Fin n → Word n → Vec d}

theorem pair (ok : robust γ u v h) (pd : 0 < δ) (pr : 0 < ρ)
    (near : fits δ v) (i j : Fin n) :
    - (2*ρ*δ)*slack γ (fun k => P u v k k) i j +
      slack (ρ^2*δ^2) (fun _ => 0) i j ≤ δ^2*distSq (u i) (u j) := by
  by_cases e : i = j
  · subst j
    simp [slack,distSq]
    linarith
  have w : 2*γ - (P u v i i + P u v j j) ≤
      (P u v i j - P u v j j) - (P u v i i - P u v j i) := by
    linarith [yes ok i j e,yes ok j i (Ne.symm e)]
  have r := mul_le_mul_of_nonneg_left w (show 0 ≤ 2*ρ*δ by positivity)
  simp only [slack,e,ite_false,P] at r ⊢
  linarith [RankSavings.young (u i) (u j) (v (leaf i)) (v (leaf j)) δ ρ,
    mul_le_mul_of_nonneg_left (near i j e) (sq_nonneg ρ)]

def reach (n d : ℕ) (δ ρ : ℝ) :=
  δ * (ρ^2*((n:ℝ)-1)+d) / (2*ρ*((n:ℝ)-1))

theorem averageBound (hn : 2 ≤ n) (pos : 0 < γ) (ok : robust γ u v h)
    (c : contractive u) (pd : 0 < δ) (pr : 0 < ρ) (near : fits δ v) :
    n*(γ-reach n d δ ρ) < ∑ i, P u v i i := by
  have np : 0 < n := by omega
  have s := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => pair ok pd pr near i j))
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,accounting,Finset.sum_const_zero] at s
  have a := s.trans_lt (mul_lt_mul_of_pos_left (RankSavings.budget np pos ok c) (sq_pos_of_pos pd))
  have big : (2:ℝ) ≤ n := by exact_mod_cast hn
  have nn : 0 < (n:ℝ)-1 := by linarith
  have r : 2*ρ*((n:ℝ)-1)*reach n d δ ρ = δ * (ρ^2*((n:ℝ)-1)+d) :=
    mul_div_cancel₀ _ (by positivity)
  apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ 4*ρ*δ*((n:ℝ)-1) by positivity)
  linarith [congrArg (· * (2*δ*n)) r]

theorem combined (hn : 4 ≤ n) (pos : 0 < γ) (feas : d ∈ feasible n γ δ w B)
    (hd : d < n) (pd : 0 < δ) (pr : 0 < ρ) (pw : 0 ≤ w)
    (pt : 0 < t) (cap : t ≤ γ+w/2) (hi : t ≤ 2*γ) :
    value n γ (γ-δ) w + TiltedBudget.gain n d δ t +
      (2*(γ-t)+w)*n*(δ-reach n d δ ρ) < B := by
  obtain ⟨a,b,g,ok,c,f,z⟩ := feas
  have avg := averageBound (by omega) pos ok c pd pr f
  have l := (TiltedBudget.fromAverage hn pos ok c hd avg.le pw pt cap hi).trans_le z
  unfold value TiltedBudget.gain at l ⊢
  linarith

theorem minimum (hd : d ∈ feasible 1000 1 (1/2) 1 1001000) : 695 ≤ d := by
  by_contra! l
  have r := combined (t:=3/5) (ρ:=5/6) (by decide) (by norm_num) hd (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [value,TiltedBudget.gain,reach] at r
  have small : (d:ℝ) ≤ 694 := by exact_mod_cast (show d ≤ 694 by omega)
  linarith

end DeepThought.PairTilt
