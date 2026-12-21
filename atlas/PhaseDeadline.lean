import Mathlib
namespace DeepThought.PhaseDeadline
abbrev Circle1 := AddCircle (1 : ℝ)
noncomputable def rates (q d : ℕ) (i : Fin d) : Circle1 :=
  ↑(1 / (q : ℝ)^(i.val+1))

theorem digit {q m : ℕ} (hq : 0 < q)
    (h : ‖(↑((m : ℝ) / q) : Circle1)‖ < 1 / (q : ℝ)) : q ∣ m := by
  have z := AddCircle.norm_div_natCast (p := (1 : ℝ)) (m := m) (n := q)
  rw [mul_one, one_mul] at z
  rw [z] at h
  have a := (div_lt_div_iff_of_pos_right (show 0 < (q : ℝ) by positivity)).mp h
  have b : min (m % q) (q - m % q) < 1 := by exact_mod_cast a
  have c := Nat.mod_lt m hq
  exact Nat.dvd_of_mod_eq_zero (by omega)

theorem necessary {q d n : ℕ} (hq : 0 < q)
    (h : ∀ i : Fin d, ‖n • rates q d i‖ < 1 / (q : ℝ)) : q^d ∣ n := by
  suffices ∀ k ≤ d, q^k ∣ n from this d le_rfl
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro hk
    obtain ⟨m,hm⟩ := ih (by omega)
    have z := h ⟨k,hk⟩
    unfold rates at z
    simp only [← AddCircle.coe_nsmul,nsmul_eq_mul] at z
    have eq : (n : ℝ) * (1 / (q : ℝ)^(k+1)) = (m : ℝ) / q := by
      rw [hm,Nat.cast_mul,Nat.cast_pow,pow_succ]
      have p : (q : ℝ) ≠ 0 := by positivity
      field_simp
    rw [eq] at z
    rw [hm,pow_succ]
    exact Nat.mul_dvd_mul_left _ (digit hq z)

theorem lower {q d n : ℕ} (hq : 0 < q) (hn : 0 < n) (x : Fin d → Circle1)
    (h : dist x ((fun z => z + rates q d)^[n] x) < 1 / (q : ℝ)) : q^d ≤ n := by
  have eq (k : ℕ) : (fun z => z + rates q d)^[k] x = x + k • rates q d := by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply',ih,succ_nsmul,add_assoc]
  rw [eq,dist_eq_norm,← sub_sub,sub_self,zero_sub,norm_neg] at h
  apply Nat.le_of_dvd hn
  apply necessary hq
  intro i
  exact lt_of_le_of_lt (norm_le_pi_norm (n • rates q d) i) h

theorem exactReturn {q d : ℕ} (hq : 0 < q) (x : Fin d → Circle1) :
    (fun z => z + rates q d)^[q^d] x = x := by
  have eq (k : ℕ) : (fun z => z + rates q d)^[k] x = x + k • rates q d := by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply',ih,succ_nsmul,add_assoc]
  rw [eq]
  suffices q^d • rates q d = 0 by rw [this, add_zero]
  funext i
  simp only [Pi.smul_apply,Pi.zero_apply,rates,← AddCircle.coe_nsmul,nsmul_eq_mul,Nat.cast_pow]
  have eqr : (q : ℝ)^d * (1 / (q : ℝ)^(i.val+1)) = (q : ℝ)^(d-(i.val+1)) := by
    have e := pow_add (q : ℝ) (d-(i.val+1)) (i.val+1)
    rw [Nat.sub_add_cancel i.isLt] at e
    rw [e]
    have p : (q : ℝ) ≠ 0 := by positivity
    field_simp
  rw [eqr]
  exact (AddCircle.coe_eq_zero_iff _).mpr ⟨(q : ℤ)^(d-(i.val+1)),by simp⟩
end DeepThought.PhaseDeadline
