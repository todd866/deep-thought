import SelectiveLock

namespace DeepThought.ChainCut
open SelectiveLock
noncomputable section

/-- Edge 0 is free. The last edge may carry an external load. -/
structure Locked (c K Ω : ℝ) (J : ℕ → ℝ) (L : ℕ) : Prop where
  free : J 0 = 0
  bound : ∀ n ≤ L, |J n| ≤ K
  balance : ∀ n < L, J (n+1) - J n = freq c n - Ω

variable {c K Ω : ℝ} {J : ℕ → ℝ} {L : ℕ}

def load (Ω : ℝ) (J : ℕ → ℝ) (n : ℕ) := J n + n*Ω

theorem block (hc : 0 < c) (h : Locked c K Ω J L) (n r : ℕ) (hl : n+r ≤ L) :
    (r:ℝ)*freq c (n+r) ≤ load Ω J (n+r) - load Ω J n ∧
    load Ω J (n+r) - load Ω J n ≤ (r:ℝ)*freq c n := by
  have anti : Antitone (freq c) := by
    intro i j ij
    unfold freq
    rw [← one_div,← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    gcongr
  induction r with
  | zero => simp
  | succ r ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    have step : load Ω J (n+r.succ) = load Ω J (n+r) + freq c (n+r) := by
      unfold load
      rw [Nat.succ_eq_add_one, ← Nat.add_assoc, Nat.cast_add (n+r) 1, Nat.cast_one]
      linarith [h.balance (n+r) (by omega)]
    rw [step, Nat.cast_succ]
    have x := anti (show n+r ≤ n+r.succ by omega)
    have y := anti (show n ≤ n+r by omega)
    constructor
    · linarith [mul_le_mul_of_nonneg_left x (Nat.cast_nonneg (α := ℝ) r)]
    · linarith

theorem growth (hc : 0 < c) (h : Locked c K Ω J L) (b : ℕ) (hb : c ≤ b)
    (m : ℕ) (hl : b*2^m ≤ L) : (m:ℝ)/3 ≤ load Ω J (b*2^m) := by
  induction m with
  | zero =>
    simp only [pow_zero,mul_one] at *
    have a := (block hc h 0 b (by omega)).1
    simp [load,h.free] at a
    have z : 0 ≤ (b:ℝ)*freq c b := by unfold freq; positivity
    unfold load
    push_cast
    linarith
  | succ m ih =>
    rw [pow_succ,← mul_assoc,mul_two] at hl ⊢
    let n := b*2^m
    have hn : c ≤ (n:ℝ) := hb.trans (by exact_mod_cast
      (show b ≤ n from Nat.le_mul_of_pos_right b (by positivity)))
    have a := (block hc h n n hl).1
    have d : (1:ℝ)/3 ≤ n*freq c (n+n) := by
      unfold freq
      rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
      push_cast
      linarith
    have z : (m:ℝ)/3 ≤ load Ω J n := ih (by omega)
    rw [Nat.cast_succ]
    change _ ≤ load Ω J (n+n)
    linarith

theorem capacity (hc : 0 < c) (h : Locked c K Ω J L) (b : ℕ) (hb : c ≤ b)
    (m : ℕ) (hl : b*2^m + b*2^m ≤ L) : (m:ℝ)/3 ≤ 3*K+1 := by
  let n := b*2^m
  have a : (m:ℝ)/3 ≤ load Ω J n := growth hc h b hb m (by omega)
  have z := (block hc h n n hl).2
  have d : (n:ℝ)*freq c n ≤ 1 := by
    unfold freq
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    linarith
  have u := (abs_le.mp (h.bound n (by unfold n; omega))).2
  have v := (abs_le.mp (h.bound (n+n) hl)).1
  unfold load at a z
  rw [Nat.cast_add] at z
  linarith

theorem obstruction (hc : 0 < c) (K : ℝ) :
    ∃ B : ℕ, ∀ L ≥ B, ∀ Ω J, ¬ Locked c K Ω J L := by
  obtain ⟨b,hb⟩ := exists_nat_gt c
  obtain ⟨m,hm⟩ := exists_nat_gt (3*(3*K+1))
  refine ⟨b*2^m + b*2^m,fun L hl Ω J h => ?_⟩
  linarith [capacity hc h b hb.le m hl]

end
end DeepThought.ChainCut
