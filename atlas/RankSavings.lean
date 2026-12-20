import SimplexCost
noncomputable section
namespace DeepThought.RankSavings
open CurvatureTable NormalBudget PairDistance SimplexCost
variable {n d : ℕ} {γ δ ρ : ℝ} {u : Fin n → Vec d} {v : Word n → Vec d}
  {h : Fin n → Word n → Vec d}

theorem column (c : contractive u) (k : Fin d) : ∑ i, (u i k)^2 ≤ 1 := by
  have a (i : Fin n) : dot (u i) (axis k 1) = u i k := by
    simp [dot,axis]
  have b := c (axis k 1) (fun _ => 0)
  simp only [a] at b
  simpa [dot,distSq,axis] using b

theorem spread (f : Fin n → ℝ) :
    (∑ i, ∑ j, (f i - f j)^2) =
    2*n*(∑ i, (f i)^2) - 2*(∑ i, f i)^2 := by
  have row (i : Fin n) : (∑ j, (f i - f j)^2) =
      n*(f i)^2 - 2*f i*(∑ j, f j) + ∑ j, (f j)^2 := by
    simp only [sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  simp only [row,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,
    ← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem budget (hn : 0 < n) (pos : 0 < γ) (ok : robust γ u v h) (c : contractive u) :
    (∑ i, ∑ j, distSq (u i) (u j)) < 2*n*d := by
  have nz : ∃ k, (∑ i, u i k) ≠ 0 := by
    by_contra! z
    let t : Word n := fun _ => true
    have yes (i) : 0 < dot (u i) (v t) := by
      have a := ok i t
      simp only [t,ite_true,gauss] at a
      unfold t
      linarith [normNN (h i (fun _ => true))]
    have p := Finset.sum_pos (s := Finset.univ) (fun i _ => yes i)
      (Finset.univ_nonempty_iff.mpr ⟨⟨0,hn⟩⟩)
    unfold dot at p
    rw [Finset.sum_comm] at p
    simp only [← Finset.sum_mul,z,zero_mul,Finset.sum_const_zero,lt_self_iff_false] at p
  obtain ⟨k,hk⟩ := nz
  have e : (∑ i, ∑ j, distSq (u i) (u j)) =
      ∑ l, ∑ i, ∑ j, (u i l - u j l)^2 := by
    unfold distSq
    conv_lhs => enter [2,i]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [e]
  have b (l : Fin d) : (∑ i, ∑ j, (u i l - u j l)^2) ≤ 2*n - 2*(∑ i, u i l)^2 := by
    rw [spread (fun i => u i l)]
    linarith [mul_le_mul_of_nonneg_left (column c l) (by positivity : (0:ℝ) ≤ 2*n)]
  have s := Finset.sum_lt_sum (s := Finset.univ)
    (fun l _ => (b l).trans (show 2*n - 2*(∑ i, u i l)^2 ≤ 2*n by nlinarith))
    ⟨k,Finset.mem_univ _,(b k).trans_lt (by nlinarith [sq_pos_of_ne_zero hk])⟩
  simpa [mul_comm] using s

theorem young (a b x y : Vec d) (δ ρ : ℝ) :
    2*ρ*δ*((dot b x - dot b y) - (dot a x - dot a y)) ≤
      δ^2*distSq a b + ρ^2*distSq x y := by
  unfold distSq dot
  simp only [← Finset.sum_sub_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  nlinarith [sq_nonneg (δ*(a k-b k) + ρ*(x k-y k))]

theorem pair (ok : robust γ u v h) (pd : 0 < δ) (pr : 0 ≤ ρ)
    (near : fits δ v) (i j : Fin n) :
    - (2*ρ*δ)*slack (2*γ) (fun k => cost h (leaf k)) i j +
      slack (ρ^2*δ^2) (fun _ => 0) i j ≤ δ^2*distSq (u i) (u j) := by
  by_cases e : i = j
  · subst j
    simp [slack,distSq]
    linarith
  have w := work ok (leaf i) (leaf j)
  rw [two e] at w
  simp only [direction,sub_mul,ite_mul,one_mul,zero_mul,Finset.sum_sub_distrib,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true] at w
  unfold gap at w
  have r := mul_le_mul_of_nonneg_left w (show 0 ≤ 2*ρ*δ by positivity)
  simp only [slack,e,ite_false]
  linarith [young (u i) (u j) (v (leaf i)) (v (leaf j)) δ ρ,
    mul_le_mul_of_nonneg_left (near i j e) (sq_nonneg ρ)]

theorem required (hn : 2 ≤ n) (pos : 0 < γ) (ok : robust γ u v h)
    (c : contractive u) (pd : 0 < δ) (pr : 0 ≤ ρ) (near : fits δ v)
    (saves : total h ≤ n*(2*γ-ρ*δ)) : ((n:ℝ)-1)*ρ^2 < d := by
  have np : 0 < n := by omega
  have s := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => pair ok pd pr near i j))
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,accounting,Finset.sum_const_zero] at s
  have a := s.trans_lt (mul_lt_mul_of_pos_left (budget np pos ok c) (sq_pos_of_pos pd))
  unfold total at saves
  have big : (2:ℝ) ≤ n := by exact_mod_cast hn
  have nn : 0 ≤ (n:ℝ)-1 := by linarith
  have b := mul_le_mul_of_nonneg_left saves (show 0 ≤ 4*ρ*δ*((n:ℝ)-1) by positivity)
  apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ 2*n*δ^2 by positivity)
  linarith

theorem ninetyPercent {a : Fin 1000 → Vec d} {b : Word 1000 → Vec d}
    {g : Fin 1000 → Word 1000 → Vec d} (pos : 0 < γ) (ok : robust γ a b g)
    (c : contractive a) (pd : 0 < δ) (near : fits δ b)
    (saves : total g ≤ 1000*(2*γ-9/10*δ)) : 810 ≤ d := by
  have z := required (by decide) pos ok c pd (by norm_num : (0:ℝ) ≤ 9/10) near
    (by simpa using saves)
  have e : (809:ℝ) < d := by norm_num at z; linarith
  have k : 809 < d := by exact_mod_cast e
  omega

theorem construct (m r : ℕ) (hr : 0 < r) (lo : 0 ≤ δ) (hi : δ ≤ 2*γ) :
    ∃ (a : Fin (m+r) → Vec (m+1)) (b : Word (m+r) → Vec (m+1))
      (g : Fin (m+r) → Word (m+r) → Vec (m+1)),
      robust γ a b g ∧ contractive a ∧ fits δ b ∧ total g = (m+r:ℝ)*2*γ - m*δ := by
  let a : Fin (m+r) → Vec (m+1) := Fin.append
    (fun i : Fin m => axis i.succ 1) (fun _ : Fin r => axis 0 (1/(r:ℝ)))
  let b : Word (m+r) → Vec (m+1) := fun z => Fin.cons (γ*r)
    (fun k : Fin m => if z (Fin.castAdd r k) then γ else γ-δ)
  let drop : Fin (m+r) → ℝ := Fin.append (fun _ : Fin m => δ) (fun _ : Fin r => 0)
  let g := fun i (z : Word (m+r)) =>
    axis (0 : Fin (m+1)) (if z i then 0 else √(2*γ-drop i))
  have rp : (0:ℝ) < r := by exact_mod_cast hr
  have price (i z) : dot (g i z) (g i z) = if z i then 0 else 2*γ-drop i := by
    have nn : 0 ≤ 2*γ-drop i := by
      cases i using Fin.addCases <;> simp [drop] <;> linarith
    unfold g
    rw [project]
    split <;> simp [axis,Real.mul_self_sqrt nn]
  have base (i z) : dot (a i) (b z) = if z i then γ else γ-drop i := by
    cases i using Fin.addCases <;> simp [a,b,project,drop]
    field_simp
  refine ⟨a,b,g,?_,?_,?_,?_⟩
  · intro i z
    simp only [gauss,base,price]
    cases z i <;> simp; linarith
  · intro x y
    rw [Fin.sum_univ_add,distSq,Fin.sum_univ_succ]
    simp only [a,Fin.append_left,Fin.append_right,project,one_mul,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have big : (1:ℝ) ≤ r := by exact_mod_cast hr
    rw [add_comm]
    apply add_le_add_left
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right big (sq_nonneg (x 0 - y 0))]
  · intro i j e
    rw [← two e,distSq,Fin.sum_univ_succ,width,Fin.sum_univ_add]
    simp only [b,Fin.cons_zero,Fin.cons_succ,sub_self,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow,zero_add]
    rw [add_mul,Finset.sum_mul]
    apply le_add_of_le_of_nonneg _ (mul_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (sq_nonneg _))
    apply Finset.sum_le_sum
    intro k _
    cases p : leaf i (Fin.castAdd r k) <;> cases q : leaf j (Fin.castAdd r k) <;>
      simp [orient,ContextAlias.lost,p,q]
  · have one (i : Fin (m+r)) : cost g (leaf i) = 2*γ-drop i := by
      unfold cost
      simp only [price,leaf,decide_eq_true_eq,ne_eq,ite_not]
      simp
    rw [total,Fin.sum_univ_add]
    simp [one,drop]
    ring

end DeepThought.RankSavings
