import SimplexCost
noncomputable section
namespace DeepThought.ContextEnergy
open CurvatureTable NormalBudget PairDistance SimplexCost
variable {n d : ℕ} {γ δ w s : ℝ} {u : Fin n → Vec d} {v : Word n → Vec d}
  {h : Fin n → Word n → Vec d}

def P (u : Fin n → Vec d) (v : Word n → Vec d) (i j : Fin n) :=
  dot (u j) (v (leaf i))
def center (γ δ w : ℝ) := max (γ-δ) (-w/2)
def objective (w : ℝ) (v : Word n → Vec d) (h : Fin n → Word n → Vec d) :=
  (∑ i, dot (v (leaf i)) (v (leaf i))) + w*total h
def value (n : ℕ) (γ s w : ℝ) := n*(((n:ℝ)-1)*γ^2 + s^2 + w*(γ+s))
def error (γ s : ℝ) (u : Fin n → Vec d) (v : Word n → Vec d) :=
  ∑ i, ∑ j, (P u v i j - if i = j then s else γ)^2

theorem yes (ok : robust γ u v h) (i j : Fin n) (e : i ≠ j) : γ ≤ P u v i j := by
  have a := ok j (leaf i)
  simp only [leaf,decide_eq_true_eq,ite_eq_left e,gauss] at a
  unfold P
  linarith [normNN (h j (leaf i))]

theorem average (hn : 2 ≤ n) (ok : robust γ u v h) (c : contractive u)
    (lo : 0 ≤ δ) (near : fits δ v) :
    n*(γ-δ) ≤ ∑ i, P u v i i := by
  let f := fun i => P u v i i
  have nn (i j : Fin n) : 0 ≤ slack (γ-δ) f i j := by
    by_cases p : i = j
    · subst j; simp [slack]; linarith
    have a := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (orient (leaf i) (leaf j)) (gap u v (leaf i) (leaf j))
    have b := (c _ _).trans (near i j p)
    have z : (∑ k, orient (leaf i) (leaf j) k * gap u v (leaf i) (leaf j) k)^2 ≤
        (2*δ)^2 := by
      rw [show (∑ k, orient (leaf i) (leaf j) k ^ 2) = 2 from two p] at a
      unfold gap at *
      linarith
    have r := le_of_sq_le_sq z (by positivity)
    simp only [direction,sub_mul,ite_mul,one_mul,zero_mul,Finset.sum_sub_distrib,
      Finset.sum_ite_eq,Finset.mem_univ,ite_true] at r
    have l := yes ok i j p
    have m := yes ok j i (Ne.symm p)
    simp only [slack,p,ite_false,f,P]
    unfold P at l m
    unfold gap at r
    linarith
  have a := Finset.sum_nonneg (s := Finset.univ) (fun i _ =>
    Finset.sum_nonneg (s := Finset.univ) (fun j _ => nn i j))
  rw [accounting] at a
  have big : (2:ℝ) ≤ n := by exact_mod_cast hn
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right a (by linarith))

theorem rowExtra (_pos : 0 < γ) (ok : robust γ u v h) (c : contractive u)
    (pw : 0 ≤ w) (s : ℝ) (i : Fin n) (q : Fin n → ℝ)
    (small : ∀ j, q j ≤ if i = j then 0 else 2*γ*(P u v i j - γ)) :
    ((n:ℝ)-1)*γ^2 + s^2 + w*(γ+s) + (2*s+w)*(P u v i i-s) +
      (∑ j, (P u v i j - if i = j then s else γ)^2) + (∑ j, q j) ≤
      dot (v (leaf i)) (v (leaf i)) + w*cost h (leaf i) := by
  have k := c (v (leaf i)) (fun _ => 0)
  have norm : (∑ j, P u v i j ^ 2) ≤ dot (v (leaf i)) (v (leaf i)) := by
    simpa [P,dot,distSq,pow_two] using k
  have per (j : Fin n) :
      γ^2 + (if i = j then s^2-γ^2+(2*s+w)*(P u v i i-s)+w*(γ+s) else 0) +
      (P u v i j - if i = j then s else γ)^2 + q j ≤
      P u v i j ^ 2 + w*dot (h j (leaf i)) (h j (leaf i)) := by
    have b := small j
    by_cases e : i = j
    · subst j
      have a := ok i (leaf i)
      simp [leaf,gauss] at a
      simp only [ite_true,P] at b ⊢
      nlinarith [mul_le_mul_of_nonneg_left a pw]
    · simp only [ite_eq_right e] at b ⊢
      nlinarith [mul_nonneg pw (normNN (h j (leaf i)))]
  have a := Finset.sum_le_sum (s := Finset.univ) (fun j _ => per j)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,← Finset.mul_sum] at a
  unfold cost
  linarith

theorem rowBound (pos : 0 < γ) (ok : robust γ u v h) (c : contractive u)
    (pw : 0 ≤ w) (s : ℝ) (i : Fin n) :
    ((n:ℝ)-1)*γ^2 + s^2 + w*(γ+s) + (2*s+w)*(P u v i i-s) +
      (∑ j, (P u v i j - if i = j then s else γ)^2) ≤
      dot (v (leaf i)) (v (leaf i)) + w*cost h (leaf i) := by
  have h := rowExtra pos ok c pw s i (fun _ => 0) (by
    intro j
    split
    · exact le_rfl
    · next e => exact mul_nonneg (by positivity) (sub_nonneg.mpr (yes ok i j e)))
  simpa using h

theorem lower (hn : 2 ≤ n) (pos : 0 < γ) (ok : robust γ u v h) (c : contractive u)
    (lo : 0 ≤ δ) (near : fits δ v) (pw : 0 ≤ w) :
    value n γ (center γ δ w) w + error γ (center γ δ w) u v ≤ objective w v h := by
  let z := center γ δ w
  have paid : 0 ≤ (2*z+w)*((∑ i, P u v i i) - n*z) := by
    unfold z center
    rcases le_total (γ-δ) (-w/2) with e|e
    · rw [max_eq_right e]
      ring_nf
      exact le_rfl
    · rw [max_eq_left e]
      exact mul_nonneg (by linarith) (sub_nonneg.mpr (average hn ok c lo near))
  have a := Finset.sum_le_sum (s := Finset.univ) (fun i _ => rowBound pos ok c pw z i)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at a
  change value n γ z w + error γ z u v ≤ _
  unfold value error objective total
  linarith

theorem sharp (n : ℕ) (pos : 0 < γ) (lo : 0 ≤ δ) (hi : δ ≤ 2*γ) (pw : 0 ≤ w) :
    ∃ (a : Fin n → Vec n) (b : Word n → Vec n) (g : Fin n → Word n → Vec n),
      robust γ a b g ∧ contractive a ∧ fits δ b ∧
      objective w b g = value n γ (center γ δ w) w := by
  let s := center γ δ w
  have le : γ-s ≤ δ := by unfold s center; linarith [le_max_left (γ-δ) (-w/2)]
  have nn : 0 ≤ γ-s := sub_nonneg.mpr (max_le (by linarith) (by linarith))
  obtain ⟨a,b,g,r,c,f,t,_,_,scores⟩ := attainWithScores n (le.trans hi)
  refine ⟨a,b,g,r,c,?_,?_⟩
  · intro i j e
    nlinarith [f i j e]
  · have row (i : Fin n) : dot (b (leaf i)) (b (leaf i)) = ((n:ℝ)-1)*γ^2+s^2 := by
      have m (j : Fin n) : b (leaf i) j * b (leaf i) j =
          γ^2 + if i = j then s^2-γ^2 else 0 := by
        rw [scores]
        split <;> ring
      simp [dot,m,Finset.sum_add_distrib]
      ring
    unfold objective value
    rw [t]
    simp only [row,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    unfold s
    ring

theorem scores (hn : 2 ≤ n) (pos : 0 < γ) (ok : robust γ u v h) (c : contractive u)
    (lo : 0 ≤ δ) (near : fits δ v) (pw : 0 ≤ w)
    (opt : objective w v h = value n γ (center γ δ w) w) (i j : Fin n) :
    P u v i j = if i = j then center γ δ w else γ := by
  have l := lower hn pos ok c lo near pw
  let e := fun i j => (P u v i j - if i = j then center γ δ w else γ)^2
  have nn (k) : 0 ≤ ∑ a, e k a := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have a : e i j ≤ error γ (center γ δ w) u v :=
    (Finset.single_le_sum (f := e i) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun k _ => nn k) (Finset.mem_univ i))
  have z : e i j = 0 := le_antisymm (by linarith) (sq_nonneg _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp z)

theorem dimension (hn : 2 ≤ n) (pos : 0 < γ) (ok : robust γ u v h) (c : contractive u)
    (pd : 0 < δ) (near : fits δ v) (pw : 0 ≤ w)
    (opt : objective w v h = value n γ (center γ δ w) w) : n ≤ d := by
  by_contra! small
  obtain ⟨z,_,⟨j,nz⟩,ann,_⟩ := NormalBudget.kernel u Finset.univ (by simpa using small)
  have e (i : Fin n) : (∑ k, z k*γ) + z i*(center γ δ w-γ) = 0 := by
    have m (k : Fin n) : z k*dot (u k) (v (leaf i)) =
        z k*γ + if i = k then z k*(center γ δ w-γ) else 0 := by
      change z k * P u v i k = _
      rw [scores hn pos ok c pd.le near pw opt]
      split <;> ring
    have t := ann (v (leaf i))
    simpa only [m,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true] using t
  have neq : center γ δ w-γ ≠ 0 := sub_ne_zero.mpr
    (show center γ δ w < γ from max_lt (by linarith) (by linarith)).ne
  have same (i : Fin n) : z i = z j :=
    mul_right_cancel₀ neq (by linarith [e i,e j])
  let t : Word n := fun _ => true
  have yesAll (i) : 0 < dot (u i) (v t) := by
    have k := ok i t
    simp only [t,ite_true,gauss] at k
    unfold t
    linarith [normNN (h i (fun _ => true))]
  have good := Finset.sum_pos (s := Finset.univ) (fun i _ => yesAll i)
    (Finset.univ_nonempty_iff.mpr ⟨j⟩)
  have z0 := ann (v t)
  simp_rw [same,← Finset.mul_sum] at z0
  exact (mul_ne_zero nz good.ne') z0

end DeepThought.ContextEnergy
