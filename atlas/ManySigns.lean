import BiasEdge
noncomputable section
namespace DeepThought.ManySigns
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] {r s : ℝ}

def den (I : Type) [Fintype I] (r : ℝ) := (Fintype.card I : ℝ) + (r-1)
def channel (r : ℝ) (i y : I) := (1 + if i = y then r-1 else 0) / den I r

theorem pos (I : Type) [Fintype I] (h : 1 < r) : 0 < den I r := by
  unfold den
  exact add_pos_of_nonneg_of_pos (by positivity) (by linarith)

theorem expand (r : ℝ) (i : I) (f : I → ℝ) :
    ∑ y, channel r i y * f y = ((∑ y, f y) + (r-1)*f i)/den I r := by
  simp [channel,div_mul_eq_mul_div,← Finset.sum_div,add_mul,Finset.sum_add_distrib,ite_mul]

theorem normed (h : 1 < r) (i : I) : ∑ y, channel r i y = 1 := by
  have a := expand r i (fun _ => 1)
  simp only [mul_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at a
  rw [a]
  exact div_self (pos I h).ne'

def sim (I : Type) [Fintype I] [DecidableEq I] (r : ℝ) (P : I → A → ℝ) :=
  ∃ k : I → A → ℝ, (∀ y x, 0 ≤ k y x) ∧ (∀ y, ∑ x, k y x = 1) ∧
    ∀ i x, P i x = ∑ y, channel r i y * k y x

theorem test (h : 1 < r) (P : I → A → ℝ) (mass : ∀ i, ∑ x, P i x = 1) :
    sim I r P ↔ ∀ i x, ∑ j, P j x ≤ den I r * P i x := by
  have p := pos I h
  constructor
  · rintro ⟨k,l,_,e⟩ i x
    have eq (j : I) : den I r * P j x = (∑ y, k y x) + (r-1)*k j x := by
      rw [e,expand r j (fun y => k y x),mul_div_cancel₀ _ p.ne']
    have sum : ∑ j, P j x = ∑ j, k j x := by
      apply mul_left_cancel₀ p.ne'
      rw [Finset.mul_sum]
      simp_rw [eq]
      rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      unfold den
      ring
    rw [sum,eq]
    exact le_add_of_nonneg_right (mul_nonneg (by linarith) (l i x))
  · intro a
    let k := fun i x => (den I r * P i x - ∑ j, P j x)/(r-1)
    have u : 0 < r-1 := by linarith
    refine ⟨k,fun i x => div_nonneg (sub_nonneg.mpr (a i x)) u.le,?_,?_⟩
    · intro i
      unfold k
      rw [← Finset.sum_div,Finset.sum_sub_distrib,← Finset.mul_sum,mass,Finset.sum_comm]
      simp_rw [mass]
      simp [den,div_eq_iff u.ne']
    · intro i x
      have sum : ∑ j, k j x = ∑ j, P j x := by
        unfold k
        rw [← Finset.sum_div,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,
          Finset.card_univ,nsmul_eq_mul,div_eq_iff u.ne']
        unfold den
        ring
      rw [expand r i (fun y => k y x),sum,eq_div_iff p.ne']
      unfold k
      rw [mul_div_cancel₀ _ u.ne']
      ring

theorem ratios (h : 1 < r) {P : I → A → ℝ} (a : sim I r P) (i j : I) (x : A) :
    P j x ≤ r * P i x := by
  obtain ⟨k,l,_,e⟩ := a
  rw [e,e]
  simp only [expand r j (fun y => k y x),expand r i (fun y => k y x)]
  rw [← mul_div_assoc,div_le_div_iff_of_pos_right (pos I h)]
  have b : k j x ≤ ∑ y, k y x := Finset.single_le_sum (f:=fun y => k y x)
    (fun y _ => l y x) (Finset.mem_univ _)
  linarith [mul_le_mul_of_nonneg_left b (show 0 ≤ r-1 by linarith),
    mul_nonneg (show 0 ≤ r*(r-1) by nlinarith) (l i x)]

def word (r : ℝ) {t : ℕ} (i : I) (x : Fin t → I) := ∏ j, channel r i (x j)

theorem massWord (h : 1 < r) (i : I) (t : ℕ) : ∑ x : Fin t → I, word r i x = 1 := by
  have a : (∏ _j : Fin t, ∑ y, channel r i y) = 1 := by simp [normed h]
  rw [Fintype.prod_sum] at a
  exact a

theorem column (h : 1 < r) {t : ℕ} (x : Fin t → I) (i : I) :
    0 ≤ word r i x ∧ (∀ j, word r j x ≤ r^t * word r i x) ∧
    ∑ j, word r j x ≤ den I (r^t) * word r i x := by
  induction t with
  | zero => simp [word,den]
  | succ t ih =>
    let w : Fin t → I := fun j => x j.succ
    obtain ⟨nn,ub,sm⟩ := ih w
    have p := pos I h
    have lo (j : I) : 1/den I r ≤ channel r j (x 0) := by
      unfold channel
      apply div_le_div_of_nonneg_right _ p.le
      split <;> linarith
    have eq (j : I) : word r j x = channel r j (x 0) * word r j w := Fin.prod_univ_succ _
    have a : word r i w / den I r ≤ word r i x := by
      rw [eq,div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (by simpa using lo i) nn
    have b : 0 < r := by linarith
    refine ⟨le_trans (div_nonneg nn p.le) a,?_,?_⟩
    · intro j
      have u : channel r j (x 0) ≤ r / den I r := by
        unfold channel
        apply div_le_div_of_nonneg_right _ p.le
        split <;> linarith
      rw [eq j]
      calc
        _ ≤ channel r j (x 0) * (r^t * word r i w) :=
          mul_le_mul_of_nonneg_left (ub j) ((by positivity : 0 ≤ 1/den I r).trans (lo j))
        _ ≤ (r / den I r) * (r^t * word r i w) := mul_le_mul_of_nonneg_right u (by positivity)
        _ = r^(t+1) * (word r i w / den I r) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left a (by positivity)
    · have swap (j : I) : channel r j (x 0) = channel r (x 0) j := by simp [channel,eq_comm]
      have dn := pos I (one_lt_pow₀ h (Nat.succ_ne_zero t))
      apply le_trans _ (mul_le_mul_of_nonneg_left a dn.le)
      simp_rw [eq,swap]
      rw [expand r (x 0) (fun j => word r j w),← mul_div_assoc,div_le_div_iff_of_pos_right p]
      unfold den at sm ⊢
      rw [pow_succ]
      linarith [mul_le_mul_of_nonneg_left (ub (x 0)) (show 0 ≤ r-1 by linarith)]

theorem exactPower [Nontrivial I] (h : 1 < r) (u : 1 < s) (t : ℕ) :
    sim I s (fun i (x : Fin t → I) => word r i x) ↔ r^t ≤ s := by
  constructor
  · intro a
    obtain ⟨i,j,ne⟩ := exists_pair_ne I
    have e := ratios u a j i (fun _ => i)
    have p := pos I h
    simp [word,channel,Ne.symm ne,one_div] at e
    field_simp at e
    exact e
  · intro g
    apply (test u _ (fun i => massWord h i t)).mpr
    intro i x
    have a := column h x i
    exact a.2.2.trans (mul_le_mul_of_nonneg_right (by unfold den; linarith) a.1)

end DeepThought.ManySigns
