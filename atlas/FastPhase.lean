import PhaseDeadline
namespace DeepThought.FastPhase
open DeepThought.PhaseDeadline
noncomputable section

def speed (q i : ℕ) : ℝ :=
  1 / (q : ℝ) + if i = 0 then 0 else 1 / (q : ℝ)^(i+1)
def spin (q d : ℕ) (i : Fin d) : Circle1 := ↑(speed q i.val)

theorem band {q : ℕ} (hq : 2 ≤ q) (i : ℕ) :
    1 / (q : ℝ) ≤ speed q i ∧ speed q i ≤ 1 / (q : ℝ) + 1 / (q : ℝ)^2 := by
  unfold speed
  have p : (2 : ℝ) ≤ q := by exact_mod_cast hq
  split
  · constructor <;> simp
  · constructor
    · exact le_add_of_nonneg_right (by positivity)
    · apply add_le_add_right
      exact one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by linarith) (by omega))

theorem anchor {q n : ℕ} (hq : 0 < q) (h : q ∣ n) :
    n • (↑(1 / (q : ℝ)) : Circle1) = 0 := by
  obtain ⟨m,rfl⟩ := h
  rw [← AddCircle.coe_nsmul,nsmul_eq_mul,Nat.cast_mul]
  apply (AddCircle.coe_eq_zero_iff _).mpr
  refine ⟨m,?_⟩
  have p : (q : ℝ) ≠ 0 := by positivity
  rw [zsmul_eq_mul]
  push_cast
  field_simp

theorem cancel {q d n : ℕ} (hq : 0 < q) (h : q ∣ n) :
    n • spin q d = n • rates q d := by
  funext i
  simp only [Pi.smul_apply,spin,speed,rates]
  split
  · rename_i eq
    rw [eq,add_zero,pow_one]
  · rw [AddCircle.coe_add,smul_add,anchor hq h,zero_add]

theorem fullReturn {q d : ℕ} (hq : 0 < q) :
    q^d • spin q d = 0 := by
  by_cases hd : d = 0
  · subst d; funext i; exact Fin.elim0 i
  rw [cancel hq (dvd_pow_self q hd)]
  have r := exactReturn (d := d) hq 0
  have eq (k : ℕ) : (fun z => z + rates q d)^[k] 0 = k • rates q d := by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply',ih,succ_nsmul]
  rwa [eq] at r

theorem joint {q d n : ℕ} (hq : 0 < q) :
    ‖n • spin q d‖ < 1 / (q : ℝ) ↔ q^d ∣ n := by
  have p : 0 < 1 / (q : ℝ) := by positivity
  by_cases hd : d = 0
  · subst d
    have z : spin q 0 = 0 := by funext i; exact Fin.elim0 i
    rw [z,smul_zero,norm_zero,pow_zero]
    exact iff_of_true p (one_dvd _)
  constructor
  · intro h
    have z := lt_of_le_of_lt (norm_le_pi_norm (n • spin q d) ⟨0,by omega⟩) h
    simp only [Pi.smul_apply,spin,speed,ite_true,add_zero,← AddCircle.coe_nsmul,
      nsmul_eq_mul,mul_one_div] at z
    rw [cancel hq (digit hq z)] at h
    exact necessary hq (fun i => lt_of_le_of_lt (norm_le_pi_norm (n • rates q d) i) h)
  · intro hdv
    obtain ⟨m,rfl⟩ := hdv
    rw [Nat.mul_comm,mul_smul,fullReturn hq,smul_zero,norm_zero]
    exact p

/-- Every non-anchor phase returns together after just q-1 steps. -/
theorem tailReturn {q d : ℕ} (hq : 2 ≤ q) (i : Fin d) (hi : i.val ≠ 0) :
    ‖(q-1) • spin q d i‖ < 1 / (q : ℝ) := by
  have p : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have qp : 0 < (q : ℝ) := by linarith
  have a : 1 / (q : ℝ) < speed q i.val := by
    unfold speed
    rw [ite_eq_right hi]
    exact lt_add_of_pos_right _ (by positivity)
  have b := (band hq i.val).2
  have low : 1 - 1 / (q : ℝ) < ((q : ℝ)-1) * speed q i.val := by
    calc
      _ = ((q : ℝ)-1) * (1 / (q : ℝ)) := by field_simp
      _ < _ := mul_lt_mul_of_pos_left a (by linarith)
  have high : ((q : ℝ)-1) * speed q i.val < 1 := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left b (by linarith : 0 ≤ (q : ℝ)-1))
    field_simp
    nlinarith
  have small : |((q : ℝ)-1) * speed q i.val - 1| < 1 / (q : ℝ) := by
    rw [abs_of_neg (by linarith)]
    linarith
  have half := small.le.trans (one_div_le_one_div_of_le (by norm_num) p)
  have z : (↑(1 : ℝ) : Circle1) = 0 := by simp
  unfold spin
  rw [← AddCircle.coe_nsmul,nsmul_eq_mul,Nat.cast_sub (by omega),Nat.cast_one]
  have t := (AddCircle.norm_coe_eq_abs_iff 1 (by norm_num)).mpr
    (show |((q : ℝ)-1) * speed q i.val - 1| ≤ |(1 : ℝ)| / 2 by simpa using half)
  rw [AddCircle.coe_sub,z,sub_zero] at t
  exact t.trans_lt small

theorem firstReturn {q d : ℕ} (hq : 0 < q) (i : Fin d) (hi : i.val = 0) :
    q • spin q d i = 0 := by
  simp only [spin,speed,hi,ite_true,add_zero]
  exact anchor hq (dvd_refl _)

/-- With half the tolerance, a whole open ball of speeds has
the same first simultaneous return. -/
theorem stable {q d n : ℕ} (hq : 0 < q) (hn : 0 < n) (le : n ≤ q^d)
    (a : Fin d → Circle1)
    (err : (q : ℝ)^d * ‖a - spin q d‖ < (1 / (q : ℝ)) / 2) :
    ‖n • a‖ < (1 / (q : ℝ)) / 2 ↔ n = q^d := by
  have b : ‖n • a - n • spin q d‖ < (1 / (q : ℝ)) / 2 := by
    rw [← smul_sub]
    apply lt_of_le_of_lt norm_nsmul_le
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast le)
      (norm_nonneg _)) err
  constructor
  · intro h
    have c := norm_sub_le (n • a) (n • a - n • spin q d)
    rw [sub_sub_cancel] at c
    have dv := (joint (d := d) (n := n) hq).mp (by linarith)
    exact le_antisymm le (Nat.le_of_dvd hn dv)
  · rintro rfl
    rwa [fullReturn hq,sub_zero] at b
end
end DeepThought.FastPhase
