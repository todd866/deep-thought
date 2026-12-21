import FastPhase
namespace DeepThought.ShortPeriods
open DeepThought.PhaseDeadline DeepThought.FastPhase
noncomputable section

def width (p : ℕ) := Nat.log 3 p
def unit (p : ℕ) : Circle1 := ↑(1 / (p : ℝ))
def rate (p j : ℕ) : Circle1 := unit 10 + (3^j : ℕ) • unit p

theorem stretch (x : Circle1) (h : ‖x‖ < 1/10) :
    ‖(3 : ℕ) • x‖ = 3 * ‖x‖ := by
  obtain ⟨r⟩ := x
  change ‖(↑r : Circle1)‖ < 1/10 at h
  change ‖(3 : ℕ) • (↑r : Circle1)‖ = 3 * ‖(↑r : Circle1)‖
  have eq : (↑(r - (round r : ℝ)) : Circle1) = ↑r := by
    rw [AddCircle.coe_sub]
    have z : (↑(round r : ℝ) : Circle1) = 0 :=
      (AddCircle.coe_eq_zero_iff _).mpr ⟨round r, by simp⟩
    rw [z,sub_zero]
  have a : |r - (round r : ℝ)| < 1/10 := by simpa [AddCircle.norm_eq] using h
  rw [← eq,← AddCircle.coe_nsmul,nsmul_eq_mul]
  push_cast
  rw [(AddCircle.norm_coe_eq_abs_iff 1 (by norm_num)).mpr (by
      rw [abs_mul]; norm_num; linarith),
    (AddCircle.norm_coe_eq_abs_iff 1 (by norm_num)).mpr (by norm_num; linarith),
    abs_mul]
  norm_num

theorem ladder {k : ℕ} (x : Circle1)
    (h : ∀ j ≤ k, ‖(3^j : ℕ) • x‖ < 1/10) :
    (3 : ℝ)^k * ‖x‖ < 1/10 := by
  have eq (j : ℕ) (l : j ≤ k) : ‖(3^j : ℕ) • x‖ = (3 : ℝ)^j * ‖x‖ := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',mul_smul,stretch _ (h j (by omega)),ih (by omega),pow_succ',mul_assoc]
  rw [← eq k le_rfl]
  exact h k le_rfl

theorem relativeBlock {p n : ℕ} (hp : 3 ≤ p)
    (h : ∀ j < width p, ‖n • rate p j - n • unit 10‖ < 1/10) : p ∣ n := by
  have w : 0 < width p := Nat.log_pos (by decide) hp
  have b := ladder (k := width p - 1) (n • unit p) (by
    intro j l
    have a := h j (by omega)
    rwa [rate,smul_add,add_sub_cancel_left,smul_comm] at a)
  have c : (p : ℝ) < 9 * (3 : ℝ)^(width p - 1) := by
    have t := Nat.lt_pow_succ_log_self (by decide : 1 < 3) p
    rw [show (Nat.log 3 p).succ = width p - 1 + 2 by unfold width at *; omega,pow_add] at t
    exact_mod_cast (show p < 9 * 3^(width p-1) by omega)
  apply digit (by omega : 0 < p)
  rw [← mul_one_div,← nsmul_eq_mul,AddCircle.coe_nsmul]
  change ‖n • unit p‖ < _
  rw [lt_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right c.le (norm_nonneg (n • unit p))]

theorem block {p n : ℕ} (hp : 3 ≤ p) (ref : 10 ∣ n)
    (h : ∀ j < width p, ‖n • rate p j‖ < 1/10) : p ∣ n := by
  have z : n • unit 10 = 0 := anchor (by decide : 0 < 10) ref
  exact relativeBlock hp (fun j l => by rw [z,sub_zero]; exact h j l)

def hit (s : Finset ℕ) (n : ℕ) :=
  ‖n • unit 10‖ < 1/10 ∧ ∀ p ∈ s, ∀ j < width p, ‖n • rate p j‖ < 1/10

theorem exactLocal {p n : ℕ} (hp : 0 < p) (r : 10 ∣ n) (h : p ∣ n) (j : ℕ) :
    n • rate p j = 0 := by
  unfold rate unit
  rw [smul_add,anchor (by decide : 0 < 10) r,zero_add,smul_comm,anchor hp h,smul_zero]

theorem short {p : ℕ} (hp : 0 < p) (j : ℕ) : (10*p) • rate p j = 0 :=
  exactLocal hp (dvd_mul_right _ _) (dvd_mul_left _ _) j

theorem combine {s : Finset ℕ} {n : ℕ} (hs : ∀ p ∈ s, Nat.Prime p ∧ 10 < p)
    (ref : 10 ∣ n) (div : ∀ p ∈ s, p ∣ n) : 10 * (∏ p ∈ s, p) ∣ n := by
  induction s using Finset.induction_on with
  | empty => simpa using ref
  | @insert p s fresh ih =>
    obtain ⟨pr,gt⟩ := hs p (by simp)
    have c : Nat.Coprime p (10 * ∏ q ∈ s, q) := by
      apply pr.coprime_iff_not_dvd.mpr
      intro h
      rcases pr.dvd_mul.mp h with t|t
      · exact (not_le_of_gt gt) (Nat.le_of_dvd (by decide) t)
      obtain ⟨q,hq,dq⟩ := (pr.prime.dvd_finsetProd_iff id).mp t
      have eq := (Nat.prime_dvd_prime_iff_eq pr (hs q (by simp [hq])).1).mp dq
      exact fresh (eq ▸ hq)
    rw [Finset.prod_insert fresh,mul_left_comm]
    exact c.mul_dvd_of_dvd_of_dvd (div p (by simp))
      (ih (fun q h => hs q (by simp [h])) (fun q h => div q (by simp [h])))

theorem schedule {s : Finset ℕ} {n : ℕ} (hs : ∀ p ∈ s, Nat.Prime p ∧ 10 < p) :
    hit s n ↔ 10 * (∏ p ∈ s, p) ∣ n := by
  constructor
  · rintro ⟨a,b⟩
    have r : 10 ∣ n := by
      apply digit (by decide : 0 < 10)
      rw [← mul_one_div,← nsmul_eq_mul,AddCircle.coe_nsmul]
      simpa [unit] using a
    exact combine hs r (fun p h => block (by have := (hs p h).2; omega) r (b p h))
  · intro h
    have r := dvd_trans (dvd_mul_right 10 _) h
    constructor
    · rw [unit,anchor (by decide : 0 < 10) r,norm_zero]; norm_num
    · intro p hp j _
      have t : p ∣ n := dvd_trans (Finset.dvd_prod_of_mem id hp) (dvd_trans (dvd_mul_left _ 10) h)
      rw [exactLocal (hs p hp).1.pos r t,norm_zero]; norm_num

theorem exponential {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p ∧ 10 < p) :
    3^(1 + ∑ p ∈ s, width p) ≤ 10 * (∏ p ∈ s, p) := by
  rw [pow_add,pow_one,← Finset.prod_pow_eq_pow_sum]
  exact Nat.mul_le_mul (by decide) (Finset.prod_le_prod fun p h =>
    Nat.pow_log_le_self 3 (hs p h).1.ne_zero)
end
end DeepThought.ShortPeriods
