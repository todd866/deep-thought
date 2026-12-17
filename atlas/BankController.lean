import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace DeepThought.BankController

abbrev Mode := ℝ × ℝ

def tick (a : ℝ) (z : Mode) : Mode :=
  (-z.2, z.1 - a)

noncomputable def pulse (r : ℝ) (b : Bool) : ℝ :=
  if b then r / 2 else -(r / 2)

open Classical in
noncomputable def signBit (x : ℝ) : Bool :=
  if 0 < x then true else false

noncomputable def taper : ℕ → ℝ → Mode → List Bool × Mode
  | 0, _, z => ([], z)
  | n + 1, r, z =>
      let b₁ := signBit z.1
      let z₁ := tick (pulse r b₁) z
      let b₂ := signBit z₁.1
      let z₂ := tick (pulse r b₂) z₁
      let res := taper n (r / 2) z₂
      (b₁ :: b₂ :: res.1, res.2)

noncomputable def schedule : ℕ → ℝ → List Bool → List ℝ
  | 0, _, _ => []
  | n + 1, r, b₁ :: b₂ :: rest =>
      pulse r b₁ :: pulse r b₂ :: schedule n (r / 2) rest
  | _ + 1, _, [] => []
  | _ + 1, _, [_] => []

def runPulses : List ℝ → Mode → Mode
  | [], z => z
  | a :: as, z => runPulses as (tick a z)

noncomputable def replay (n : ℕ) (r : ℝ) (w : List Bool) (z : Mode) : Mode :=
  runPulses (schedule n r w) z

theorem taper_word_length : ∀ (n : ℕ) (r : ℝ) (z : Mode),
    (taper n r z).1.length = 2 * n
  | 0, _, _ => rfl
  | n + 1, r, z => by
      dsimp only [taper]
      rw [List.length_cons, List.length_cons, taper_word_length n]
      omega

theorem taper_replay : ∀ (n : ℕ) (r : ℝ) (z : Mode),
    replay n r (taper n r z).1 z = (taper n r z).2
  | 0, _, _ => rfl
  | n + 1, r, z => by
      dsimp only [taper, replay, schedule, runPulses]
      exact taper_replay n (r / 2) _

theorem pulse_signBit_pos {x r : ℝ} (h : 0 < x) :
    pulse r (signBit x) = r / 2 := by
  simp [pulse, signBit, h]

theorem pulse_signBit_nonpos {x r : ℝ} (h : ¬ 0 < x) :
    pulse r (signBit x) = -(r / 2) := by
  simp [pulse, signBit, h]

theorem abs_sub_pulse_signBit {x r : ℝ} (hx : |x| ≤ r) :
    |x - pulse r (signBit x)| ≤ r / 2 := by
  rw [abs_le] at hx ⊢
  by_cases h : 0 < x
  · rw [pulse_signBit_pos h]
    constructor <;> linarith
  · have hle : x ≤ 0 := not_lt.mp h
    rw [pulse_signBit_nonpos h]
    constructor <;> linarith

theorem round_bound {r : ℝ} {z : Mode} (hx : |z.1| ≤ r) (hy : |z.2| ≤ r) :
    |(tick (pulse r (signBit (tick (pulse r (signBit z.1)) z).1))
        (tick (pulse r (signBit z.1)) z)).1| ≤ r / 2 ∧
    |(tick (pulse r (signBit (tick (pulse r (signBit z.1)) z).1))
        (tick (pulse r (signBit z.1)) z)).2| ≤ r / 2 := by
  dsimp only [tick]
  constructor
  · rw [abs_neg]
    exact abs_sub_pulse_signBit hx
  · apply abs_sub_pulse_signBit
    rw [abs_neg]
    exact hy

theorem taper_bound : ∀ (n : ℕ) (r : ℝ) (z : Mode),
    |z.1| ≤ r → |z.2| ≤ r →
    |(taper n r z).2.1| ≤ r / 2 ^ n ∧ |(taper n r z).2.2| ≤ r / 2 ^ n
  | 0, _, _, hx, hy => by
      dsimp only [taper]
      rw [pow_zero, div_one]
      exact ⟨hx, hy⟩
  | n + 1, r, z, hx, hy => by
      have ⟨hx', hy'⟩ := round_bound hx hy
      have ih := taper_bound n (r / 2) _ hx' hy'
      have hdiv : (r / 2) / 2 ^ n = r / 2 ^ (n + 1) := by
        rw [div_div]
        congr 1
        ring
      dsimp only [taper]
      rw [← hdiv]
      exact ih

theorem one_le_two_pow : ∀ k : ℕ, (1 : ℝ) ≤ 2 ^ k
  | 0 => by simp
  | k + 1 => by
      have hk := one_le_two_pow k
      rw [pow_succ]
      linarith

noncomputable def bankMode (n : ℕ) (z : ℕ → Mode) (j : ℕ) : List Bool × Mode :=
  taper (n - j) (1 / 2 ^ j) (z j)

theorem bank_replay (n : ℕ) (z : ℕ → Mode) (j : ℕ) :
    replay (n - j) (1 / 2 ^ j) (bankMode n z j).1 (z j) = (bankMode n z j).2 :=
  taper_replay (n - j) (1 / 2 ^ j) (z j)

theorem bank_bound (n : ℕ) (z : ℕ → Mode)
    (hz : ∀ j, |(z j).1| ≤ 1 / 2 ^ j ∧ |(z j).2| ≤ 1 / 2 ^ j) (j : ℕ) :
    |(bankMode n z j).2.1| ≤ 1 / 2 ^ n ∧ |(bankMode n z j).2.2| ≤ 1 / 2 ^ n := by
  by_cases hj : j ≤ n
  · have h := taper_bound (n - j) (1 / 2 ^ j) (z j) (hz j).1 (hz j).2
    have hrad : (1 / (2 : ℝ) ^ j) / (2 : ℝ) ^ (n - j) = 1 / (2 : ℝ) ^ n := by
      rw [div_div, ← pow_add, Nat.add_sub_of_le hj]
    dsimp only [bankMode]
    rw [← hrad]
    exact h
  · have hnj : n ≤ j := by omega
    have hzero : n - j = 0 := Nat.sub_eq_zero_of_le hnj
    have hpos : (0 : ℝ) < 2 ^ n := by linarith [one_le_two_pow n]
    have hpow : (2 : ℝ) ^ n ≤ 2 ^ j := by
      rw [← Nat.add_sub_of_le hnj, pow_add]
      exact le_mul_of_one_le_right hpos.le (one_le_two_pow (j - n))
    have hmono : (1 : ℝ) / 2 ^ j ≤ 1 / 2 ^ n :=
      one_div_le_one_div_of_le hpos hpow
    dsimp only [bankMode]
    rw [hzero]
    dsimp only [taper]
    exact ⟨(hz j).1.trans hmono, (hz j).2.trans hmono⟩

theorem sum_two_mul_sub : ∀ n : ℕ,
    ∑ j ∈ Finset.range n, 2 * (n - j) = n * (n + 1)
  | 0 => by simp
  | n + 1 => by
      rw [Finset.sum_range_succ]
      have hstep : ∑ j ∈ Finset.range n, 2 * (n + 1 - j) =
          ∑ j ∈ Finset.range n, (2 * (n - j) + 2) :=
        Finset.sum_congr rfl fun j hj => by
          have := Finset.mem_range.mp hj
          omega
      have hconst : ∑ _ ∈ Finset.range n, (2 : ℕ) = n * 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        simp
      have hlast : n + 1 - n = 1 := by omega
      rw [hstep, Finset.sum_add_distrib, sum_two_mul_sub n, hconst, hlast]
      ring

theorem bank_word_length_sum (n : ℕ) (z : ℕ → Mode) :
    ∑ j ∈ Finset.range n, (bankMode n z j).1.length = n * (n + 1) := by
  have hlen : ∑ j ∈ Finset.range n, (bankMode n z j).1.length =
      ∑ j ∈ Finset.range n, 2 * (n - j) :=
    Finset.sum_congr rfl fun j _ => taper_word_length (n - j) (1 / 2 ^ j) (z j)
  rw [hlen, sum_two_mul_sub]

end DeepThought.BankController
