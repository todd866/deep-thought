import FullCurvature
noncomputable section
namespace DeepThought.RigidGeometry
open CurvatureTable NormalBudget FullCurvature

variable {n d : ℕ} {γ r : ℝ} {u : Fin n → Vec d} {v : Word n → Vec d}
  {h : Fin n → Word n → Vec d}

def gap (a b : Vec d) (t : ℝ) := ∑ k, (a k - t*b k)^2

theorem expandGap (a b : Vec d) (t : ℝ) :
    gap a b t = dot a a + t^2 * dot b b - 2*t*dot a b := by
  unfold gap dot
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

def slack (γ : ℝ) (u : Fin n → Vec d) (v : Word n → Vec d)
    (h : Fin n → Word n → Vec d) (x : Word n) :=
  dot (agg u x) (v x) + cost h x - n*γ

def loss (γ r : ℝ) (u : Fin n → Vec d) (v : Word n → Vec d)
    (h : Fin n → Word n → Vec d) (x : Word n) :=
  gap (agg u x) (v x) r + 2*r*slack γ u v h x + 2*r*(r-1)*cost h x

theorem identity (eq : r^2 = 2^n) (γ : ℝ) (u : Fin n → Vec d)
    (v : Word n → Vec d) (h : Fin n → Word n → Vec d) :
    (∑ x, loss γ r u v h x) = r^2*(full u v h - 2*γ*n*r) := by
  have e (x : Word n) : loss γ r u v h x =
      dot (agg u x) (agg u x) + r^2*dot (v x) (v x) + 2*r^2*cost h x - 2*r*(n*γ) := by
    rw [loss,expandGap,slack]; ring
  simp_rw [e]
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have card : (Fintype.card (Word n) : ℝ) = 2^n := by simp [Word]
  change size (agg u) + r^2*size v + 2*r^2*mixed h - _ = _
  rw [card,parseval,← eq,full]
  ring

theorem components (ok : robust γ u v h) (hr : 1 < r) (eq : r^2 = 2^n)
    (opt : full u v h = 2*γ*n*r) (x : Word n) :
    (∀ k, agg u x k = r*v x k) ∧ cost h x = 0 ∧ dot (agg u x) (v x) = n*γ := by
  have gn (y : Word n) : 0 ≤ gap (agg u y) (v y) r :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have sn (y : Word n) : 0 ≤ slack γ u v h y := sub_nonneg.mpr (row ok y)
  have cn (y : Word n) : 0 ≤ cost h y := Finset.sum_nonneg (fun _ _ => normNN _)
  have rp : 0 < r := by linarith
  have dp : 0 < r-1 := by linarith
  have nn (y : Word n) : 0 ≤ loss γ r u v h y := by
    unfold loss
    exact add_nonneg (add_nonneg (gn y) (mul_nonneg (by positivity) (sn y)))
      (mul_nonneg (by positivity) (cn y))
  have z := identity eq γ u v h
  rw [opt,sub_self,mul_zero] at z
  have t := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => nn y)).mp z x (Finset.mem_univ _)
  unfold loss at t
  have a := mul_nonneg (by positivity : 0 ≤ 2*r) (sn x)
  have b := mul_nonneg (by positivity : 0 ≤ 2*r*(r-1)) (cn x)
  have c : cost h x = 0 := by
    apply (mul_eq_zero.mp (show 2*r*(r-1)*cost h x = 0 by linarith [gn x])).resolve_left
    positivity
  have s : slack γ u v h x = 0 := by
    apply (mul_eq_zero.mp (show 2*r*slack γ u v h x = 0 by linarith [gn x])).resolve_left
    positivity
  have g : gap (agg u x) (v x) r = 0 := by linarith [gn x]
  refine ⟨?_,c,by unfold slack at s; linarith⟩
  intro k
  unfold gap at g
  have m := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp g k (Finset.mem_univ _)
  nlinarith

theorem cross (ok : robust γ u v h) (hr : 1 < r) (eq : r^2 = 2^n)
    (opt : full u v h = 2*γ*n*r) (x : Word n) (i : Fin n) :
    dot (u i) (v x) = sign i x * γ := by
  obtain ⟨_,c,p⟩ := components ok hr eq opt x
  have zero (j : Fin n) : dot (h j x) (h j x) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => normNN (h j x))).mp c j (Finset.mem_univ _)
  have ge (j : Fin n) : 0 ≤ sign j x * dot (u j) (v x) - γ := by
    have k := ok j x
    cases e : x j <;> simp [e,sign,gauss,zero] at k ⊢ <;> linarith
  have s : (∑ j, (sign j x * dot (u j) (v x) - γ)) = 0 := by
    rw [Finset.sum_sub_distrib,← expand,p]
    simp
  have k := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => ge j)).mp s i (Finset.mem_univ _)
  cases e : x i <;> simp [sign,e] at k ⊢ <;> linarith

theorem scaled (ok : robust γ u v h) (hr : 1 < r) (eq : r^2 = 2^n)
    (opt : full u v h = 2*γ*n*r) (x : Word n) (a : Vec d) :
    r * dot (v x) a = ∑ j, sign j x * dot (u j) a := by
  rw [← expand]
  unfold dot
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [(components ok hr eq opt x).1 k,mul_assoc]

theorem gram (ok : robust γ u v h) (hr : 1 < r) (eq : r^2 = 2^n)
    (opt : full u v h = 2*γ*n*r) (i j : Fin n) :
    dot (u i) (u j) = if i = j then r*γ else 0 := by
  have m (x : Word n) :
      (∑ k, sign i x * sign k x * dot (u k) (u j)) = sign i x * sign j x * (r*γ) := by
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum,← scaled ok hr eq opt x (u j),symmetry,cross ok hr eq opt]
    ring
  have e := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => m x)
  rw [Finset.sum_comm,← Finset.sum_mul,orthogonal] at e
  simp_rw [← Finset.sum_mul,orthogonal] at e
  simp [ite_mul] at e
  have nz : (2:ℝ)^n ≠ 0 := by positivity
  split at e
  · next k => rw [ite_eq_left k]; exact mul_left_cancel₀ nz e
  · next k => rw [ite_eq_right k]; exact (mul_eq_zero.mp e).resolve_left nz

def changes (x y : Word n) := (Finset.univ.filter (fun i => x i ≠ y i)).card

theorem cube (ok : robust γ u v h) (hr : 1 < r) (eq : r^2 = 2^n)
    (opt : full u v h = 2*γ*n*r) (x y : Word n) :
    r * gap (v x) (v y) 1 = 4*γ*changes x y := by
  have k (a b : Word n) :
      r * dot (v a) (v b) = ∑ i, sign i a * (sign i b * γ) := by
    rw [scaled ok hr eq opt]
    simp_rw [cross ok hr eq opt]
  have f (i : Fin n) :
      sign i x * (sign i x * γ) + sign i y * (sign i y * γ) -
        2*(sign i x * (sign i y * γ)) = if x i ≠ y i then 4*γ else 0 := by
    cases a : x i <;> cases b : y i <;> simp [sign,a,b] <;> ring
  have t := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => f i)
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    ← k,← k,← k,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul] at t
  rw [expandGap]
  unfold changes
  linarith

theorem stability (ok : robust γ u v h) (hr : 1 < r) (eq : r^2 = 2^n) :
    (∑ x, ∑ k, (agg u x k / r - v x k)^2) ≤ full u v h - 2*γ*n*r := by
  have rp : 0 < r := by linarith
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos rp)
  rw [← identity eq,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  have a : 0 ≤ slack γ u v h x := sub_nonneg.mpr (row ok x)
  have b : 0 ≤ cost h x := Finset.sum_nonneg (fun _ _ => normNN _)
  have c : 0 < r-1 := by linarith
  have k : r^2 * (∑ i, (agg u x i / r - v x i)^2) = gap (agg u x) (v x) r := by
    rw [Finset.mul_sum,gap]
    apply Finset.sum_congr rfl
    intro i _
    field_simp
  rw [k,loss]
  exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))

end DeepThought.RigidGeometry
