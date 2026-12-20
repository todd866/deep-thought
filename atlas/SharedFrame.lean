import SimplexCost
noncomputable section
namespace DeepThought.SharedFrame
open CurvatureTable NormalBudget PairDistance SimplexCost
variable {n d : ℕ} {γ δ : ℝ}

def lift (w : Vec d) : Vec (d+1) :=
  Fin.cons (1/1000 : ℝ) (fun k => 999/1000 * w k)

def state (γ δ : ℝ) (w : Vec d) : Vec (d+1) :=
  Fin.cons (1000 * (γ + (999/1000)*(211/200)*δ/50))
    (fun k => -(211/200)*δ*w k)

theorem response (a b : Vec d) :
    dot (lift a) (state γ δ b) = γ - (999/1000)*(211/200)*δ*(dot a b - 1/50) := by
  unfold dot
  rw [Fin.sum_univ_succ]
  simp only [lift,state,Fin.cons_zero,Fin.cons_succ]
  have e (k : Fin d) : 999/1000*a k * (-(211/200)*δ*b k) =
      -(999/1000)*(211/200)*δ*(a k*b k) := by ring
  simp only [e,← Finset.mul_sum]
  ring

theorem diameter (a b : Vec d) (aa : dot a a = 7/8) (bb : dot b b = 7/8)
    (ab : -(1/50) ≤ dot a b) :
    distSq (state γ δ a) (state γ δ b) ≤ 2*δ^2 := by
  unfold distSq
  rw [Fin.sum_univ_succ]
  simp only [state,Fin.cons_zero,Fin.cons_succ,sub_self,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,zero_add]
  have e (k : Fin d) : (-(211/200)*δ*a k - -(211/200)*δ*b k)^2 =
      (211/200)^2*δ^2*(a k*a k+b k*b k-2*(a k*b k)) := by ring
  simp only [e,← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  unfold dot at aa bb ab
  rw [aa,bb]
  nlinarith [mul_le_mul_of_nonneg_left ab (sq_nonneg δ)]

theorem gain (hn : n ≤ 1000) (w : Fin n → Vec d) (c : contractive w) :
    contractive (fun i => lift (w i)) := by
  intro x y
  let a : Vec d := fun k => x k.succ
  let b : Vec d := fun k => y k.succ
  have e (i : Fin n) (z : Vec (d+1)) :
      dot (lift (w i)) z = z 0/1000 + 999/1000*dot (w i) (fun k => z k.succ) := by
    unfold dot
    rw [Fin.sum_univ_succ]
    simp only [lift,Fin.cons_zero,Fin.cons_succ,mul_assoc,← Finset.mul_sum]
    ring
  have row (i : Fin n) : (dot (lift (w i)) x - dot (lift (w i)) y)^2 ≤
      (x 0-y 0)^2/1000 + 999/1000*(dot (w i) a-dot (w i) b)^2 := by
    rw [e,e]
    unfold a b
    nlinarith [sq_nonneg ((x 0-y 0) - (dot (w i) (fun k => x k.succ) -
      dot (w i) (fun k => y k.succ)))]
  refine (Finset.sum_le_sum (fun i _ => row i)).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,distSq,Fin.sum_univ_succ]
  apply add_le_add
  · have big : (n:ℝ) ≤ 1000 := by exact_mod_cast hn
    nlinarith [mul_le_mul_of_nonneg_right big (sq_nonneg (x 0-y 0))]
  · have nn : 0 ≤ distSq a b := Finset.sum_nonneg fun _ _ => sq_nonneg _
    change _ ≤ distSq a b
    linarith [c a b]

theorem build (hn : n ≤ 1000) (w : Fin n → Vec d) (c : contractive w)
    (diag : ∀ i, dot (w i) (w i) = 7/8)
    (off : ∀ i j, i ≠ j → |dot (w i) (w j)| ≤ 1/50)
    (lo : 0 ≤ δ) (hi : δ ≤ 2*γ) :
    ∃ (a : Fin n → Vec (d+1)) (b : Word n → Vec (d+1))
      (g : Fin n → Word n → Vec (d+1)),
      robust γ a b g ∧ contractive a ∧ fits δ b ∧ total g ≤ n*(2*γ-9/10*δ) := by
  classical
  let a := fun i => lift (w i)
  let pick := fun z : Word n => if h : ∃ i, leaf i = z then w h.choose else fun _ => 0
  have atLeaf (i : Fin n) : pick (leaf i) = w i := by
    have h : ∃ j, leaf j = leaf i := ⟨i,rfl⟩
    have p := congrFun h.choose_spec i
    simp [leaf] at p
    unfold pick
    rw [dite_eq_left h,p]
  let b := fun z => state γ δ (pick z)
  let p := fun i z => dot (a i) (b z)
  have lower (i z) : (if z i then γ else -γ) ≤ p i z := by
    change _ ≤ dot (lift (w i)) (state γ δ (pick z))
    rw [response]
    by_cases e : ∃ j, leaf j = z
    · obtain ⟨j,rfl⟩ := e
      rw [atLeaf]
      by_cases ij : i = j
      · subst j
        rw [diag]
        simp only [leaf,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,ite_false]
        linarith
      · have k := (abs_le.mp (off i j ij)).2
        simp only [leaf,decide_eq_true_eq,ite_eq_left (Ne.symm ij)]
        nlinarith [mul_le_mul_of_nonneg_left k lo]
    · have zro : pick z = fun _ => 0 := dite_eq_right e
      rw [zro]
      simp [dot]
      split <;> linarith
  let g := fun i (z : Word n) =>
    axis (0 : Fin (d+1)) (if z i then 0 else √(p i z + γ))
  have price (i z) : dot (g i z) (g i z) = if z i then 0 else p i z + γ := by
    have nn : 0 ≤ p i z + γ := by
      have k := lower i z
      split at k <;> linarith
    unfold g
    rw [project]
    split <;> simp [axis,Real.mul_self_sqrt nn]
  refine ⟨a,b,g,?_,gain hn w c,?_,?_⟩
  · intro i z
    have k := lower i z
    simp only [gauss,price]
    change if z i then γ ≤ p i z - _ else p i z - _ ≤ -γ
    cases e : z i <;> simp [e] at k ⊢; linarith
  · intro i j e
    unfold b
    rw [atLeaf,atLeaf]
    exact diameter _ _ (diag i) (diag j) (abs_le.mp (off i j e)).1
  · have one (i : Fin n) : cost g (leaf i) ≤ 2*γ-9/10*δ := by
      unfold cost
      simp only [price,leaf,decide_eq_true_eq,ne_eq,ite_not]
      rw [Finset.sum_ite_eq,ite_eq_left (Finset.mem_univ _)]
      change dot (lift (w i)) (state γ δ (pick (leaf i))) + γ ≤ _
      rw [response,atLeaf,diag]
      linarith
    exact (Finset.sum_le_sum (fun i _ => one i)).trans_eq (by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul])

end DeepThought.SharedFrame
