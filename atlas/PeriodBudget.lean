import ShortPeriods
namespace DeepThought.PeriodBudget
open DeepThought.ShortPeriods
noncomputable section

def blocks (m : ℕ) := Nat.primesLE (m^2) \ Finset.range 11
def dimension (m : ℕ) := 1 + ∑ p ∈ blocks m, width p

theorem valid {m p : ℕ} (h : p ∈ blocks m) : p.Prime ∧ 10 < p := by
  simp only [blocks,Finset.mem_sdiff,Nat.mem_primesLE,Finset.mem_range] at h
  exact ⟨h.1.2,by omega⟩

theorem many {m : ℕ} (hm : 2 ≤ m) : m ≤ 4 * Nat.primeCounting (m^2) := by
  have c := Chebyshev.pi_ge_of_four_le (show 4 ≤ m^2 by nlinarith)
  have p : 1 < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
  have l := Real.log_le_sub_one_of_pos (by linarith : 0 < (m : ℝ))
  have a : (m : ℝ)/4 ≤ (Nat.primeCounting (m^2) : ℝ) := by
    refine le_trans ?_ c
    push_cast
    rw [Real.log_pow]
    push_cast
    apply (le_div_iff₀ (mul_pos (by norm_num) (Real.log_pos p))).mpr
    have t : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith [mul_le_mul_of_nonneg_left l (by linarith : 0 ≤ (m : ℝ)),
      mul_le_mul_of_nonneg_left t (sq_nonneg (m : ℝ))]
  have u : (m : ℝ) ≤ 4 * (Nat.primeCounting (m^2) : ℝ) := by linarith
  exact_mod_cast u

theorem size {m : ℕ} (hm : 2 ≤ m) : m ≤ 4 * (dimension m + 10) := by
  have t := many hm
  rw [← Nat.primesLE_card_eq_primeCounting] at t
  have c : (Nat.primesLE (m^2)).card ≤ (blocks m).card + 11 := by
    simpa [blocks] using (Finset.card_le_card_sdiff_add_card
      (s := Nat.primesLE (m^2)) (t := Finset.range 11))
  have v : (blocks m).card ≤ ∑ p ∈ blocks m, width p := by
    calc
      _ = ∑ _p ∈ blocks m, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum (fun p h =>
        Nat.log_pos (by decide) (by have := (valid h).2; omega))
  unfold dimension
  omega

theorem budget {m p : ℕ} (hm : 2 ≤ m) (h : p ∈ blocks m) (j : ℕ) :
    ∃ n : ℕ, 0 < n ∧ n ≤ 160 * (dimension m + 10)^2 ∧ n • rate p j = 0 := by
  have b := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp h).1).1
  have z := Nat.pow_le_pow_left (size hm) 2
  refine ⟨10*p, Nat.mul_pos (by decide) (valid h).1.pos,?_,short (valid h).1.pos j⟩
  nlinarith

theorem collective {m n : ℕ} (hn : 0 < n) (h : hit (blocks m) n) :
    3 ^ dimension m ≤ n :=
  (exponential (s := blocks m) (fun _ h => valid h)).trans
    (Nat.le_of_dvd hn ((schedule (fun _ h => valid h)).mp h))

/-- Any selected subfamily of r modes returns exactly by the r-th
power of the local budget. The reference is also back at that step. -/
theorem partialReturn {m : ℕ} (hm : 2 ≤ m) (s : Finset (ℕ × ℕ))
    (ok : ∀ a ∈ s, a.1 ∈ blocks m) :
    ∃ n : ℕ, 0 < n ∧ n ≤ 10 * (160 * (dimension m + 10)^2)^s.card ∧
      n • unit 10 = 0 ∧ ∀ a ∈ s, n • rate a.1 a.2 = 0 := by
  let P := ∏ a ∈ s, a.1
  have pp : 0 < P := Finset.prod_pos fun a h => (valid (ok a h)).1.pos
  have b : P ≤ (160 * (dimension m + 10)^2)^s.card := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod
    intro a h
    have t := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp (ok a h)).1).1
    have z := Nat.pow_le_pow_left (size hm) 2
    nlinarith
  refine ⟨10*P,by positivity,Nat.mul_le_mul_left _ b,?_,?_⟩
  · exact DeepThought.FastPhase.anchor (by decide : 0 < 10) (dvd_mul_right _ _)
  · intro a h
    apply exactLocal (valid (ok a h)).1.pos (dvd_mul_right _ _)
    exact dvd_trans (Finset.dvd_prod_of_mem Prod.fst h) (dvd_mul_left _ _)
end
end DeepThought.PeriodBudget
