import SimplexCost
noncomputable section
namespace DeepThought.FlexibleFrame
open CurvatureTable NormalBudget PairDistance SimplexCost
variable {n d : ℕ} {γ δ A ε α t β : ℝ}

def lift (α β : ℝ) (w : Vec d) : Vec (d+1) :=
  Fin.cons (β : ℝ) (fun k => α * w k)

def state (β α t ε γ δ : ℝ) (w : Vec d) : Vec (d+1) :=
  Fin.cons ((γ + α*t*δ*ε)/β)
    (fun k => -t*δ*w k)

theorem response (pb : 0 < β) (a b : Vec d) :
    dot (lift α β a) (state β α t ε γ δ b) = γ - α*t*δ*(dot a b - ε) := by
  unfold dot
  rw [Fin.sum_univ_succ]
  simp only [lift,state,Fin.cons_zero,Fin.cons_succ]
  have e (k : Fin d) : α*a k * (-t*δ*b k) =
      -α*t*δ*(a k*b k) := by ring
  simp only [e,← Finset.mul_sum]
  field_simp
  ring

theorem diameter (scale : t^2*(A+ε) ≤ 1) (a b : Vec d) (aa : dot a a = A) (bb : dot b b = A)
    (ab : -(ε) ≤ dot a b) :
    distSq (state β α t ε γ δ a) (state β α t ε γ δ b) ≤ 2*δ^2 := by
  unfold distSq
  rw [Fin.sum_univ_succ]
  simp only [state,Fin.cons_zero,Fin.cons_succ,sub_self,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,zero_add]
  have e (k : Fin d) : (-t*δ*a k - -t*δ*b k)^2 =
      t^2*δ^2*(a k*a k+b k*b k-2*(a k*b k)) := by ring
  simp only [e,← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  unfold dot at aa bb ab
  rw [aa,bb]
  nlinarith only [mul_le_mul_of_nonneg_left ab (show 0 ≤ t^2*δ^2 by positivity),
    mul_le_mul_of_nonneg_right scale (sq_nonneg δ)]

theorem gain (pa : 0 < α) (sa : α < 1) (hn : (n:ℝ)*β^2 ≤ 1-α) (w : Fin n → Vec d) (c : contractive w) :
    contractive (fun i => lift α β (w i)) := by
  intro x y
  let a : Vec d := fun k => x k.succ
  let b : Vec d := fun k => y k.succ
  have e (i : Fin n) (z : Vec (d+1)) :
      dot (lift α β (w i)) z = β*z 0 + α*dot (w i) (fun k => z k.succ) := by
    unfold dot
    rw [Fin.sum_univ_succ]
    simp only [lift,Fin.cons_zero,Fin.cons_succ,mul_assoc,← Finset.mul_sum]
  have row (i : Fin n) : (dot (lift α β (w i)) x - dot (lift α β (w i)) y)^2 ≤
      β^2/(1-α)*(x 0-y 0)^2 + α*(dot (w i) a-dot (w i) b)^2 := by
    rw [e,e]
    unfold a b
    have h : 0 < 1-α := by linarith
    field_simp
    nlinarith only [mul_nonneg pa.le (sq_nonneg (β*(x 0-y 0) - (1-α)*
      (dot (w i) (fun k => x k.succ) - dot (w i) (fun k => y k.succ))))]
  refine (Finset.sum_le_sum (fun i _ => row i)).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,distSq,Fin.sum_univ_succ]
  apply add_le_add
  · have h : 0 < 1-α := by linarith
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right hn (sq_nonneg (x 0-y 0))]
  · have nn : 0 ≤ distSq a b := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [← Finset.mul_sum]
    change _ ≤ distSq a b
    nlinarith [mul_le_mul_of_nonneg_left (c a b) pa.le]

theorem build (pa : 0 < α) (sa : α < 1) (pb : 0 < β)
    (hn : (n:ℝ)*β^2 ≤ 1-α) (pt : 0 ≤ t) (pe : 0 ≤ ε)
    (scale : t^2*(A+ε) ≤ 1) (cap : α*t*(A-ε) ≤ 1) (w : Fin n → Vec d) (c : contractive w)
    (diag : ∀ i, dot (w i) (w i) = A)
    (off : ∀ i j, i ≠ j → |dot (w i) (w j)| ≤ ε)
    (lo : 0 ≤ δ) (hi : δ ≤ 2*γ) :
    ∃ (a : Fin n → Vec (d+1)) (b : Word n → Vec (d+1))
      (g : Fin n → Word n → Vec (d+1)),
      robust γ a b g ∧ contractive a ∧ fits δ b ∧ total g ≤ n*(2*γ-α*t*(A-ε)*δ) := by
  classical
  let a := fun i => lift α β (w i)
  let pick := fun z : Word n => if h : ∃ i, leaf i = z then w h.choose else fun _ => 0
  have atLeaf (i : Fin n) : pick (leaf i) = w i := by
    have h : ∃ j, leaf j = leaf i := ⟨i,rfl⟩
    have p := congrFun h.choose_spec i
    simp [leaf] at p
    unfold pick
    rw [dite_eq_left h,p]
  let b := fun z => state β α t ε γ δ (pick z)
  let p := fun i z => dot (a i) (b z)
  have lower (i z) : (if z i then γ else -γ) ≤ p i z := by
    change _ ≤ dot (lift α β (w i)) (state β α t ε γ δ (pick z))
    rw [response pb]
    by_cases e : ∃ j, leaf j = z
    · obtain ⟨j,rfl⟩ := e
      rw [atLeaf]
      by_cases ij : i = j
      · subst j
        rw [diag]
        simp only [leaf,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,ite_false]
        linarith [mul_le_mul_of_nonneg_right cap lo]
      · have k := (abs_le.mp (off i j ij)).2
        simp only [leaf,decide_eq_true_eq,ite_eq_left (Ne.symm ij)]
        nlinarith [mul_le_mul_of_nonneg_left k (show 0 ≤ α*t*δ by positivity)]
    · have zro : pick z = fun _ => 0 := dite_eq_right e
      rw [zro]
      simp [dot]
      split <;> linarith [show 0 ≤ α*t*δ*ε by positivity]
  let g := fun i (z : Word n) =>
    axis (0 : Fin (d+1)) (if z i then 0 else √(p i z + γ))
  have price (i z) : dot (g i z) (g i z) = if z i then 0 else p i z + γ := by
    have nn : 0 ≤ p i z + γ := by
      have k := lower i z
      split at k <;> linarith
    unfold g
    rw [project]
    split <;> simp [axis,Real.mul_self_sqrt nn]
  refine ⟨a,b,g,?_,gain pa sa hn w c,?_,?_⟩
  · intro i z
    have k := lower i z
    simp only [gauss,price]
    change if z i then γ ≤ p i z - _ else p i z - _ ≤ -γ
    cases e : z i <;> simp [e] at k ⊢; linarith
  · intro i j e
    unfold b
    rw [atLeaf,atLeaf]
    exact diameter scale _ _ (diag i) (diag j) (abs_le.mp (off i j e)).1
  · have one (i : Fin n) : cost g (leaf i) ≤ 2*γ-α*t*(A-ε)*δ := by
      unfold cost
      simp only [price,leaf,decide_eq_true_eq,ne_eq,ite_not]
      rw [Finset.sum_ite_eq,ite_eq_left (Finset.mem_univ _)]
      change dot (lift α β (w i)) (state β α t ε γ δ (pick (leaf i))) + γ ≤ _
      rw [response pb,atLeaf,diag]
      linarith
    exact (Finset.sum_le_sum (fun i _ => one i)).trans_eq (by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul])

end DeepThought.FlexibleFrame
