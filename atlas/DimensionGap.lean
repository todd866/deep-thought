import ContextEnergy
noncomputable section
namespace DeepThought.DimensionGap
open CurvatureTable NormalBudget PairDistance SimplexCost ContextEnergy
variable {n d : ℕ} {γ δ w s : ℝ} {u : Fin n → Vec d} {v : Word n → Vec d}
  {h : Fin n → Word n → Vec d}
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

def combine (u : Fin n → Vec d) : E n →ₗ[ℝ] Vec d where
  toFun x := ∑ j, x j • u j
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.smul_sum,mul_smul]

theorem annihilate (x : E n) (z : x ∈ (combine u).ker) (y : Vec d) :
    ∑ j, dot (u j) y * x j = 0 := by
  have eq := LinearMap.mem_ker.mp z
  unfold dot
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  have a : ∑ j, x j * u j i = 0 := by
    simpa [combine,Finset.sum_apply] using congrFun eq i
  simp_rw [show ∀ j, u j i * y i * x j = x j * u j i * y i by intro j; ring]
  rw [← Finset.sum_mul,a,zero_mul]

theorem unitLoss (hn : 0 ≤ (n:ℝ)*γ^2 - 2*γ*(γ-s))
    (x : E n) (norm : ‖x‖ = 1) :
    (γ-s)^2 ≤ ∑ i, ((γ-s)*x i - γ*(∑ j, x j))^2 := by
  have one : (∑ i, (x i)^2) = 1 := by
    simpa [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs] using
      (show ‖x‖^2 = 1 by rw [norm,one_pow])
  let a := ∑ j, x j
  have m (i) : ((γ-s)*x i-γ*a)^2 =
      (γ-s)^2*(x i)^2 - (2*(γ-s)*γ*a)*x i + (γ*a)^2 := by ring
  change _ ≤ ∑ i, ((γ-s)*x i-γ*a)^2
  simp only [m,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,one,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold a
  linarith [mul_nonneg hn (sq_nonneg (∑ j, x j))]

theorem rankError (u : Fin n → Vec d) (v : Word n → Vec d)
    (hn : 0 ≤ (n:ℝ)*γ^2 - 2*γ*(γ-s)) :
    ((n:ℝ)-d)*(γ-s)^2 ≤ error γ s u v := by
  let K := (combine u).ker
  let r := Module.finrank ℝ K
  let b := stdOrthonormalBasis ℝ K
  let z : Fin r → E n := K.subtypeₗᵢ ∘ b
  have orth : Orthonormal ℝ z := b.orthonormal.comp_linearIsometry K.subtypeₗᵢ
  let e : Fin n → E n := fun i => WithLp.toLp 2
    (fun j => P u v i j - if i = j then s else γ)
  have coeff (k : Fin r) (i : Fin n) :
      inner ℝ (z k) (e i) = (γ-s)*z k i - γ*(∑ j, z k j) := by
    have a := annihilate (u := u) (z k) (b k).property (v (leaf i))
    have m (j : Fin n) : e i j * z k j =
        dot (u j) (v (leaf i))*z k j - γ*z k j +
          (if i = j then (γ-s)*z k j else 0) := by
      simp only [e,P]
      split <;> ring
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct,Pi.star_apply,star_trivial,m,Finset.sum_add_distrib,
      Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true,← Finset.mul_sum,a]
    ring
  have per (i) : (∑ k, ((γ-s)*z k i-γ*(∑ j, z k j))^2) ≤
      ∑ j, (P u v i j - if i = j then s else γ)^2 := by
    have a := orth.sum_inner_products_le (s := Finset.univ) (e i)
    simp only [coeff,Real.norm_eq_abs,sq_abs,EuclideanSpace.norm_sq_eq] at a
    exact a
  have total := Finset.sum_le_sum (s := Finset.univ) (fun i _ => per i)
  rw [Finset.sum_comm] at total
  have a := Finset.sum_le_sum (s := Finset.univ) (fun k => fun _ =>
    unitLoss hn (z k) (orth.norm_eq_one k))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at a
  have dim : n ≤ d+r := by
    have t := (combine u).finrank_range_add_finrank_ker
    have l := (combine u).range.finrank_le
    simp [E,Vec] at t l
    exact t.ge.trans (Nat.add_le_add_right l _)
  have dr : (n:ℝ) ≤ d+r := by exact_mod_cast dim
  exact (mul_le_mul_of_nonneg_right (by linarith : (n:ℝ)-d ≤ r) (sq_nonneg _)).trans
    (a.trans total)


theorem penalty (hn : 4 ≤ n) (pos : 0 < γ) (ok : robust γ u v h) (c : contractive u)
    (lo : 0 ≤ δ) (hi : δ ≤ 2*γ) (near : fits δ v) (pw : 0 ≤ w) :
    value n γ (center γ δ w) w + ((n:ℝ)-d)*(γ-center γ δ w)^2 ≤ objective w v h := by
  have big : (4:ℝ) ≤ n := by exact_mod_cast hn
  have a : γ-center γ δ w ≤ 2*γ := by
    unfold center
    linarith [le_max_left (γ-δ) (-w/2)]
  have b : 0 ≤ (n:ℝ)*γ^2 - 2*γ*(γ-center γ δ w) := by
    nlinarith [mul_le_mul_of_nonneg_right big (sq_nonneg γ),
      mul_le_mul_of_nonneg_left a pos.le]
  exact (add_le_add_right (rankError u v b) _).trans
    (ContextEnergy.lower (by omega) pos ok c lo near pw)

theorem grouped (m r : ℕ) (hr : 0 < r) (lo : 0 ≤ δ) (hi : δ ≤ 2*γ) (w : ℝ) :
    ∃ (a : Fin (m+r) → Vec (m+1)) (b : Word (m+r) → Vec (m+1))
      (g : Fin (m+r) → Word (m+r) → Vec (m+1)),
      robust γ a b g ∧ contractive a ∧ fits δ b ∧ objective w b g = value (m+r) γ (γ-δ) w + r*δ*(2*γ+w-δ) := by
  let a : Fin (m+r) → Vec (m+1) := Fin.append
    (fun i : Fin m => axis i.succ 1) (fun _ : Fin r => axis 0 (1/√(r:ℝ)))
  let b : Word (m+r) → Vec (m+1) := fun z => Fin.cons (γ*√(r:ℝ))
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
    have sq := Real.sq_sqrt rp.le
    rw [add_comm]
    apply add_le_add_left
    field_simp
    rw [sq]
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
    have col (k : Fin m) :
        (∑ i, (b (leaf i) k.succ)^2) =
          ((m:ℝ)+r)*γ^2 + ((γ-δ)^2-γ^2) := by
      have e (i : Fin (m+r)) : (b (leaf i) k.succ)^2 =
          γ^2 + if i = Fin.castAdd r k then (γ-δ)^2-γ^2 else 0 := by
        simp only [b,Fin.cons_succ,leaf,decide_eq_true_eq,ne_eq,ite_not]
        split <;> ring
      simp [e,Finset.sum_add_distrib]
    have mag : (∑ i, dot (b (leaf i)) (b (leaf i))) =
        ((m:ℝ)+r)*(γ^2*r) + m*(((m:ℝ)+r)*γ^2 + ((γ-δ)^2-γ^2)) := by
      unfold dot
      simp only [← pow_two]
      rw [Finset.sum_comm,Fin.sum_univ_succ]
      simp only [col]
      simp [b,mul_pow,Real.sq_sqrt rp.le]
      ring
    rw [objective,mag,total,Fin.sum_univ_add]
    simp [one,drop,value]
    ring

theorem plateau (pos : 0 < γ) (pw : 0 ≤ w) (sat : γ+w/2 ≤ δ) (hi : δ ≤ 2*γ)
    (hd : 0 < d) (le : d ≤ n) :
    ∃ (a : Fin n → Vec d) (b : Word n → Vec d) (g : Fin n → Word n → Vec d),
      robust γ a b g ∧ contractive a ∧ fits δ b ∧
      objective w b g = value n γ (center γ δ w) w + ((n:ℝ)-d+1)*(γ+w/2)^2 := by
  cases d with
  | zero => omega
  | succ m =>
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ n by omega)
    obtain ⟨a,b,g,ok,c,near,cost⟩ := grouped m r (by omega)
      (show 0 ≤ γ+w/2 by linarith) (sat.trans hi) w
    refine ⟨a,b,g,ok,c,?_,?_⟩
    · intro i j e
      nlinarith [near i j e]
    · have e : center γ δ w = γ-(γ+w/2) := by
        unfold center
        rw [max_eq_right (by linarith)]
        ring
      rw [cost,e]
      push_cast
      ring

end DeepThought.DimensionGap
