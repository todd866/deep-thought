import RowBudget
noncomputable section
namespace DeepThought.OneDirection
open CurvatureTable NormalBudget PairDistance SimplexCost ContextEnergy DimensionGap StrictBudget RowBudget
variable {n d : ℕ} {γ δ w B : ℝ} {u : Fin n → Vec 1} {v : Word n → Vec 1}
  {h : Fin n → Word n → Vec 1}

theorem cross (a b x y : Vec 1) :
    dot a x * dot b y = dot b x * dot a y := by
  simp [dot]
  ring

theorem paired (pos : 0 < γ) (ok : robust γ u v h) (i j : Fin n) (ne : i ≠ j) :
    0 ≤ (P u v i i - γ) + (P u v j j - γ) := by
  let t : Word n := fun _ => true
  have hp (k) : 0 < dot (u k) (v t) := by
    have a := ok k t
    simp only [t,ite_true,gauss] at a
    unfold t
    linarith [normNN (h k (fun _ => true))]
  have g (k l : Fin n) (e : k ≠ l) : 0 < P u v k k := by
    have r := mul_pos (pos.trans_le (yes ok k l e)) (hp k)
    unfold P at r ⊢
    rw [← cross (u k) (u l)] at r
    exact pos_of_mul_pos_left r (hp l).le
  have p := mul_le_mul (yes ok i j ne) (yes ok j i ne.symm) pos.le (pos.le.trans (yes ok i j ne))
  have eq : P u v i i * P u v j j = P u v i j * P u v j i := cross _ _ _ _
  have b := le_of_sq_le_sq (show (2*γ)^2 ≤ (P u v i i+P u v j j)^2 by
    nlinarith [sq_nonneg (P u v i i-P u v j j)]) (add_pos (g i j ne) (g j i ne.symm)).le
  linarith

theorem lower (hn : 2 ≤ n) (pos : 0 < γ) (ok : robust γ u v h) (c : contractive u)
    (pw : 0 ≤ w) : value n γ γ w ≤ objective w v h := by
  have avg := sumPair (fun i => P u v i i-γ) Finset.univ (by simpa using hn) (paired pos ok)
  have a := mul_nonneg (show 0 ≤ 2*γ+w by positivity) avg
  have r := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => rowBound pos ok c pw γ i)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,← Finset.mul_sum] at r
  have nn : 0 ≤ error γ γ u v := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold error at nn
  unfold objective value total
  linarith

theorem criterion (hn : 2 ≤ n) (pos : 0 < γ) (pw : 0 ≤ w) :
    1 ∈ feasible n γ δ w B ↔ value n γ γ w ≤ B := by
  constructor
  · rintro ⟨a,b,g,ok,c,_,z⟩
    exact (lower hn pos ok c pw).trans z
  · intro l
    have build : 1 ∈ feasible (0+n) γ δ w B := by
      obtain ⟨a,b,g,ok,c,f,z⟩ := grouped 0 n (by omega) (le_refl (0:ℝ)) (by linarith : 0 ≤ 2*γ) w
      refine ⟨a,b,g,ok,c,?_,?_⟩
      · intro i j e
        nlinarith [f i j e]
      · simpa using z.le.trans (by simpa using l)
    simpa using build

theorem fixed (pw : 0 ≤ w) :
    1 ∈ feasible 1000 1 (1/2) w 1001000 ↔ w ≤ 1/2 := by
  rw [criterion (by decide) (by norm_num) pw]
  norm_num [value]
  constructor <;> intro h <;> linarith

theorem relative : IsLeast (feasible 1000 1 (1/2) (1/2) 1000250) 751 := by
  have r := weightedBudget (n:=1000) (γ:=1) (δ:=1/2) (w:=1/2) (k:=250)
    (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
  norm_num [value] at r
  exact r

theorem positiveDimension (hn : 0 < n) (pos : 0 < γ)
    (hd : d ∈ feasible n γ δ w B) : 1 ≤ d := by
  cases d with
  | zero =>
    obtain ⟨a,b,g,ok,_⟩ := hd
    have p := ok ⟨0,hn⟩ (fun _ => true)
    simp [gauss,dot] at p
    linarith
  | succ => omega

theorem allBudgets (hn : 4 ≤ n) (pos : 0 < γ) (lo : 0 < δ) (hi : δ ≤ 2*γ)
    (pw : 0 ≤ w) (cap : w ≤ 2*δ) (reg : δ ≤ γ+w/2)
    {k : ℕ} (kp : 1 ≤ k) (kle : k ≤ n) :
    IsLeast (feasible n γ δ w (value n γ (γ-δ) w + k*δ*(2*γ+w-δ))) (n-k+1) := by
  by_cases small : k+2 ≤ n
  · exact weightedBudget hn pos lo hi pw cap reg kp small
  constructor
  · have build (m : ℕ) :
        m+1 ∈ feasible (m+k) γ δ w (value (m+k) γ (γ-δ) w + k*δ*(2*γ+w-δ)) := by
      obtain ⟨a,b,g,ok,c,f,z⟩ := grouped m k kp lo.le hi w
      exact ⟨a,b,g,ok,c,f,z.le⟩
    have b := build (n-k)
    rw [Nat.sub_add_cancel kle] at b
    exact b
  · intro d hd
    have positive := positiveDimension (by omega) pos hd
    by_contra! l
    have e : d = 1 := by omega
    subst d
    have bound := (criterion (by omega) pos pw).mp hd
    have gap : (k:ℝ)+1 = n := by exact_mod_cast (show k+1 = n by omega)
    unfold value at bound
    rw [← gap] at bound
    linarith [mul_pos lo (show 0 < 2*γ+w-δ by linarith)]

end DeepThought.OneDirection
