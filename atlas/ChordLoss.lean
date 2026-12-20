import TightTorus
noncomputable section
namespace DeepThought.ChordLoss
open CurvatureTable BalancedTorus TorusEncoding TightTorus
variable {I : Type} [Fintype I] {n d : ℕ}

theorem exchange (u : I → Vec d) :
    ∑ i, ∑ j, dot (u i) (u j)^2 =
    ∑ k, ∑ l, (∑ i, u i k * u i l)^2 := by
  unfold dot
  simp only [pow_two,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm (s:=Finset.univ (α:=I)) (t:=Finset.univ (α:=I))]
  have swap (g : I → I → Fin d → Fin d → ℝ) :
      (∑ i, ∑ j, ∑ k, ∑ l, g i j k l) = ∑ k, ∑ l, ∑ i, ∑ j, g i j k l := by
    calc
      _ = ∑ i, ∑ k, ∑ j, ∑ l, g i j k l :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ j, ∑ l, g i j k l := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.sum_comm (s:=Finset.univ (α:=Fin d)) (t:=Finset.univ (α:=I))]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [swap]
  repeat' (apply Finset.sum_congr rfl; intro _ _)
  ring

theorem frame (u : I → Vec d) (unit : ∀ i, dot (u i) (u i) = 1) :
    (Fintype.card I : ℝ)^2 ≤ d * ∑ i, ∑ j, dot (u i) (u j)^2 := by
  rw [exchange]
  let a := fun k l => ∑ i, u i k * u i l
  have tr : ∑ k, a k k = (Fintype.card I : ℝ) := by
    unfold a
    rw [Finset.sum_comm]
    change ∑ i, dot (u i) (u i) = _
    simp [unit]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin d => (1:ℝ)) (fun k => a k k)
  simp only [one_mul,tr,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at cs
  apply cs.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro k _
  exact Finset.single_le_sum (f:=fun l => (a k l)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)

theorem welch (u : I → Vec d) (unit : ∀ i, dot (u i) (u i) = 1)
    (e : ℝ) (off : ∀ i j, i ≠ j → |dot (u i) (u j)| ≤ e) [Nonempty I] :
    (Fintype.card I : ℝ) ≤ d * (1 + (Fintype.card I - 1 : ℝ)*e^2) := by
  classical
  have row (i : I) : ∑ j, dot (u i) (u j)^2 ≤ 1 + (Fintype.card I - 1 : ℝ)*e^2 := by
    calc
      _ ≤ ∑ j : I, (if j = i then 1-e^2 else 0) + ∑ _j : I, e^2 := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro j _
        by_cases h : j=i
        · subst j; rw [ite_eq_left rfl,unit]; linarith
        · rw [ite_eq_right h,zero_add]
          exact sq_le_sq' (abs_le.mp (off i j (Ne.symm h))).1 (abs_le.mp (off i j (Ne.symm h))).2
      _ = _ := by simp; ring
  have h := (frame u unit).trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ => row i) (by positivity))
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (Fintype.card I : ℝ))
  linarith

theorem normalize (u : I → Vec d) (a e : ℝ) (ha : 0 < a) (he : 0 ≤ e)
    (diag : ∀ i, a ≤ dot (u i) (u i))
    (small : ∀ i j, i ≠ j → |dot (u i) (u j)| ≤ e*a) [Nonempty I] :
    (Fintype.card I : ℝ) ≤ d * (1 + (Fintype.card I - 1 : ℝ)*e^2) := by
  let r := fun i => Real.sqrt (dot (u i) (u i))
  have pos (i) : 0 < r i := Real.sqrt_pos.mpr (ha.trans_le (diag i))
  have sq (i) : r i ^ 2 = dot (u i) (u i) := Real.sq_sqrt (ha.le.trans (diag i))
  let v := fun i k => u i k / r i
  have eq (i j) : dot (v i) (v j) = dot (u i) (u j) / (r i*r j) := by
    unfold dot v
    simp only [div_mul_div_comm,Finset.sum_div]
  apply welch v _ e
  · intro i j ne
    rw [eq,abs_div,abs_of_pos (mul_pos (pos i) (pos j)),div_le_iff₀ (mul_pos (pos i) (pos j))]
    apply (small i j ne).trans
    apply mul_le_mul_of_nonneg_left _ he
    have l (k) : Real.sqrt a ≤ r k := Real.sqrt_le_sqrt (diag k)
    exact (Real.mul_self_sqrt ha.le).symm.trans_le
      (mul_le_mul (l i) (l j) (Real.sqrt_nonneg _) (pos i).le)
  · intro i
    rw [eq,← pow_two,sq]
    exact div_self (ha.trans_le (diag i)).ne'

theorem obstruction (hn : 0 < n) (F : Phases n → Vec d) (c e : ℝ)
    (hc : 0 < c) (he : 0 ≤ e)
    (fit : ∀ x y, c * input x y ≤ output (F x) (F y) ∧
        output (F x) (F y) ≤ (1+e)*c * input x y) :
    (2:ℝ)*n ≤ d * (1 + (2*n-1 : ℝ)*e^2) := by
  letI : NeZero n := ⟨hn.ne'⟩
  let u := fun p : Fin n × Bool => F (tip p) - F 1
  have rad (p : Fin n × Bool) :
      c*2 ≤ output (F (tip p)) (F 1) ∧ output (F (tip p)) (F 1) ≤ (1+e)*c*2 := by
    simpa only [side] using fit (tip p) 1
  have diag (p) : 2*c ≤ dot (u p) (u p) := by
    have k := polar (F (tip p)) (F (tip p)) (F 1)
    have z : output (F (tip p)) (F (tip p)) = 0 := by simp [output]
    unfold u
    linarith [(rad p).1]
  have small (p q) (ne : p ≠ q) : |dot (u p) (u q)| ≤ e*(2*c) := by
    have a := fit (tip p) (tip q)
    rw [across p q ne] at a
    have k := polar (F (tip p)) (F (tip q)) (F 1)
    unfold u
    rw [abs_le]
    constructor <;> linarith [(rad p).1,(rad p).2,(rad q).1,(rad q).2,a.1,a.2]
  have h := normalize u (2*c) e (by positivity) he diag small
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat] at h
  rwa [mul_comm (n:ℝ) 2] at h

theorem example1024 (F : Phases 1024 → Vec 1025) (c : ℝ) (hc : 0 < c)
    (fit : ∀ x y, c * input x y ≤ output (F x) (F y) ∧
        output (F x) (F y) ≤ (10109/10000)^2*c * input x y) : False := by
  have h := obstruction (by decide) F c ((10109/10000)^2-1) hc (by norm_num)
    (fun x y => by rw [add_sub_cancel]; exact fit x y)
  norm_num at h

end DeepThought.ChordLoss
