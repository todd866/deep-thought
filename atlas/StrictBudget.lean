import DimensionGap
noncomputable section
namespace DeepThought.StrictBudget
open CurvatureTable NormalBudget PairDistance SimplexCost ContextEnergy DimensionGap
variable {n d : ℕ} {γ δ w s : ℝ} {u : Fin n → Vec d} {v : Word n → Vec d}
  {h : Fin n → Word n → Vec d}

theorem tightAt (pos : 0 < γ) (ok : robust γ u v h) (c : contractive u)
    (pw : 0 ≤ w) (opt : objective w v h ≤ value n γ s w + error γ s u v +
      (2*s+w)*((∑ i, P u v i i) - n*s))
    (i j : Fin n) (ne : i ≠ j) : P u v i j = γ := by
  let q := fun a b : Fin n => if i = a then
    (if j = b then 2*γ*(P u v i j - γ) else 0) else 0
  have small (a b : Fin n) : q a b ≤ if a = b then 0 else 2*γ*(P u v a b - γ) := by
    have nn : 0 ≤ if a = b then 0 else 2*γ*(P u v a b - γ) := by
      split
      · exact le_rfl
      · next e => exact mul_nonneg (by positivity) (sub_nonneg.mpr (yes ok a b e))
    unfold q
    split
    · next ea =>
      split
      · next eb => subst a; subst b; simp [ne]
      · exact nn
    · exact nn
  have a := Finset.sum_le_sum (s := Finset.univ)
    (fun k _ => rowExtra pos ok c pw s k (q k) (small k))
  have b : (∑ a, ∑ b, q a b) = 2*γ*(P u v i j - γ) := by
    rw [Finset.sum_comm]
    simp [q]
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,b] at a
  unfold objective total value error at opt
  apply le_antisymm _ (yes ok i j ne)
  nlinarith

theorem tightYes (pos : 0 < γ) (ok : robust γ u v h) (c : contractive u)
    (pw : 0 ≤ w) (opt : objective w v h ≤ value n γ (-w/2) w + error γ (-w/2) u v)
    (i j : Fin n) (ne : i ≠ j) : P u v i j = γ := by
  apply tightAt (s := -w/2) pos ok c pw _ i j ne
  simpa only [show 2*(-w/2)+w=0 by ring,zero_mul,add_zero] using opt

def low (γ : ℝ) (u : Fin n → Vec d) (v : Word n → Vec d) :=
  Finset.univ.filter (fun i => P u v i i < γ)

theorem independent (pos : 0 < γ) (ok : robust γ u v h)
    (eq : ∀ i j, i ≠ j → P u v i j = γ)
    (S : Finset (Fin n)) (p : Fin n) (lt : ∀ i ∈ S, i ≠ p → P u v i i < γ)
    (le : P u v p p ≤ γ) : S.card ≤ d := by
  by_contra! big
  obtain ⟨z,out,⟨j,nz⟩,ann,nn⟩ := NormalBudget.kernel u S big
  have e (i : Fin n) : z i*(γ-P u v i i) = γ*(∑ k, z k) := by
    have m (k) : z k*dot (u k) (v (leaf i)) =
        γ*z k - if i = k then z k*(γ-P u v i i) else 0 := by
      change z k * P u v i k = _
      by_cases t : i = k
      · subst k; simp; ring
      · rw [eq i k t,ite_eq_right t]; ring
    have b := ann (v (leaf i))
    simp only [m,Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
      ← Finset.mul_sum] at b
    linarith
  have nonneg (i : Fin n) : 0 ≤ z i := by
    by_cases inside : i ∈ S
    · by_cases t : i = p
      · subst i
        rcases le.eq_or_lt with a|a
        · have zero : ∑ k, z k = 0 := by
            have g := e p
            rw [a,sub_self,mul_zero] at g
            exact (mul_eq_zero.mp g.symm).resolve_left pos.ne'
          have rest (k) (ne : k ≠ p) : z k = 0 := by
            by_cases kS : k ∈ S
            · have g := e k
              rw [zero,mul_zero] at g
              exact (mul_eq_zero.mp g).resolve_right (sub_pos.mpr (lt k kS ne)).ne'
            · exact out k kS
          rw [Finset.sum_eq_single p (fun k _ h => rest k h) (by simp)] at zero
          exact zero.ge
        · exact nonneg_of_mul_nonneg_left ((e p).symm ▸ mul_nonneg pos.le nn) (sub_pos.mpr a)
      · exact nonneg_of_mul_nonneg_left ((e i).symm ▸ mul_nonneg pos.le nn) (sub_pos.mpr (lt i inside t))
    · exact (out i inside).ge
  let t : Word n := fun _ => true
  have hp (i) : 0 < dot (u i) (v t) := by
    have a := ok i t
    simp only [t,ite_true,gauss] at a
    unfold t
    linarith [normNN (h i (fun _ => true))]
  have b := Finset.sum_pos' (s := Finset.univ) (fun i _ => mul_nonneg (nonneg i) (hp i).le)
    ⟨j,Finset.mem_univ _,mul_pos (lt_of_le_of_ne (nonneg j) (Ne.symm nz)) (hp j)⟩
  exact (ann (v t)).not_gt b

theorem strictError (pos : 0 < γ) (ok : robust γ u v h) (hd : d < n) (lt : s < γ)
    (eq : ∀ i j, i ≠ j → P u v i j = γ) :
    ((n:ℝ)-d)*(γ-s)^2 < error γ s u v := by
  let S := low γ u v
  have mem (i) : i ∈ S ↔ P u v i i < γ := by simp [S,low]
  have card : S.card ≤ d := by
    by_cases a : S.Nonempty
    · obtain ⟨p,hp⟩ := a
      exact independent pos ok eq S p (fun i hi _ => (mem i).mp hi) ((mem p).mp hp).le
    · simp [Finset.not_nonempty_iff_eq_empty.mp a]
  have outside : ∃ p, p ∉ S := by
    by_contra! a
    have all := Finset.eq_univ_of_forall a
    rw [all,Finset.card_univ,Fintype.card_fin] at card
    omega
  let f := fun i => if i ∈ S then (0:ℝ) else (γ-s)^2
  have price : (∑ i, f i) = ((n:ℝ)-S.card)*(γ-s)^2 := by
    have a (i) : f i = (γ-s)^2 - if i ∈ S then (γ-s)^2 else 0 := by
      unfold f
      split <;> simp
    simp only [a,Finset.sum_sub_distrib,← Finset.sum_filter,Finset.filter_mem_eq_inter,
      Finset.univ_inter,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  have per (i) : f i ≤ (P u v i i-s)^2 := by
    unfold f
    split
    · exact sq_nonneg _
    · next h => nlinarith [le_of_not_gt (mt (mem i).mpr h)]
  have e : error γ s u v = ∑ i, (P u v i i-s)^2 := by
    unfold error
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ ne
      simp [Ne.symm ne,eq i j (Ne.symm ne)]
    · simp
  rw [e]
  rcases card.eq_or_lt with h|h
  · obtain ⟨p,hp⟩ := outside
    have high : γ < P u v p p := by
      by_contra! l
      have big := independent pos ok eq (insert p S) p (by
        intro i hi ne
        exact (mem i).mp ((Finset.mem_insert.mp hi).resolve_left ne)) l
      rw [Finset.card_insert_of_notMem hp] at big
      omega
    rw [h] at price
    rw [← price]
    apply Finset.sum_lt_sum (fun i _ => per i)
    refine ⟨p,Finset.mem_univ _,?_⟩
    unfold f
    rw [ite_eq_right hp]
    nlinarith
  · have r : (S.card:ℝ) < d := by exact_mod_cast h
    exact lt_of_lt_of_le (b := ∑ i, f i)
      (by rw [price]; exact mul_lt_mul_of_pos_right (by linarith) (sq_pos_of_ne_zero (sub_pos.mpr lt).ne'))
      (Finset.sum_le_sum (fun i _ => per i))

theorem strict (hn : 4 ≤ n) (pos : 0 < γ) (ok : robust γ u v h) (c : contractive u)
    (hd : d < n) (sat : γ+w/2 ≤ δ) (hi : δ ≤ 2*γ) (near : fits δ v) (pw : 0 ≤ w) :
    value n γ (-w/2) w + ((n:ℝ)-d)*(γ+w/2)^2 < objective w v h := by
  have big : (4:ℝ) ≤ n := by exact_mod_cast hn
  have p : 0 ≤ (n:ℝ)*γ^2 - 2*γ*(γ-(-w/2)) := by
    nlinarith [mul_le_mul_of_nonneg_right big (sq_nonneg γ),
      mul_le_mul_of_nonneg_left (sat.trans hi) pos.le]
  have a := rankError u v p
  have b := ContextEnergy.lower (by omega) pos ok c (by linarith : 0 ≤ δ) near pw
  rw [show center γ δ w = -w/2 from max_eq_right (by linarith)] at b
  by_contra! l
  have e := tightYes pos ok c pw (by linarith)
  linarith [strictError pos ok hd (show -w/2 < γ by linarith) e]

def feasible (n : ℕ) (γ δ w B : ℝ) : Set ℕ :=
  {d | ∃ (u : Fin n → Vec d) (v : Word n → Vec d) (h : Fin n → Word n → Vec d),
    robust γ u v h ∧ contractive u ∧ fits δ v ∧ objective w v h ≤ B}

theorem exactBudget (hn : 4 ≤ n) (pos : 0 < γ) (pw : 0 ≤ w) (sat : γ+w/2 ≤ δ)
    (hi : δ ≤ 2*γ) {k : ℕ} (kp : 1 ≤ k) (kle : k ≤ n) :
    IsLeast (feasible n γ δ w (value n γ (-w/2) w + k*(γ+w/2)^2)) (n-k+1) := by
  constructor
  · obtain ⟨a,b,g,ok,c,f,z⟩ := DimensionGap.plateau (n:=n) (d:=n-k+1) pos pw sat hi (by omega) (by omega)
    refine ⟨a,b,g,ok,c,f,?_⟩
    rw [z,show center γ δ w = -w/2 from max_eq_right (by linarith)]
    have eq : ((n:ℝ)-↑(n-k+1)+1) = k := by rw [Nat.cast_add,Nat.cast_sub kle,Nat.cast_one]; ring
    rw [eq]
  · intro d hd
    obtain ⟨a,b,g,ok,c,f,z⟩ := hd
    by_contra! small
    have t := strict hn pos ok c (by omega : d < n) sat hi f pw
    have e : (d:ℝ)+k ≤ n := by exact_mod_cast (show d+k ≤ n by omega)
    have l : (k:ℝ) ≤ (n:ℝ)-d := by linarith
    linarith [mul_le_mul_of_nonneg_right l (sq_nonneg (γ+w/2))]

theorem thousand : IsLeast (feasible 1000 1 2 1 999975) 901 := by
  have h := exactBudget (n:=1000) (γ:=1) (δ:=2) (w:=1) (k:=100) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
  norm_num [value] at h
  exact h

end DeepThought.StrictBudget
