import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace DeepThought.PhaseCalibration

/-- One conditional distribution in order 00,10,01,11. -/
structure NullStep where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  ha : 0 ≤ a
  hb : 0 ≤ b
  hc : 0 ≤ c
  hd : 0 ≤ d
  mass : a+b+c+d = 1
  null : 1/4 ≤ b+4*c+5*d

abbrev History := List (Fin 4)

def crossing (law : History → NullStep) : ℕ → History → ℝ → ℝ
  | 0, _, w => if 20 ≤ w then 1 else 0
  | n+1, h, w =>
    if 20 ≤ w then 1 else
    let p := law h
    p.a * crossing law n (0::h) (w*401/400) +
    p.b * crossing law n (1::h) (w*397/400) +
    p.c * crossing law n (2::h) (w*385/400) +
    p.d * crossing law n (3::h) (w*381/400)

theorem drift (p : NullStep) :
    401*p.a + 397*p.b + 385*p.c + 381*p.d ≤ 400 := by
  linarith [p.mass,p.null]

theorem bounded (law : History → NullStep) (n : ℕ) (h : History) (w : ℝ)
    (hw : 0 ≤ w) : crossing law n h w ≤ w/20 := by
  induction n generalizing h w with
  | zero => rw [crossing]; split <;> linarith
  | succ n ih =>
    rw [crossing]
    split
    · linarith
    · let p := law h
      have a := mul_le_mul_of_nonneg_left (ih (0::h) (w*401/400) (by linarith)) p.ha
      have b := mul_le_mul_of_nonneg_left (ih (1::h) (w*397/400) (by linarith)) p.hb
      have c := mul_le_mul_of_nonneg_left (ih (2::h) (w*385/400) (by linarith)) p.hc
      have d := mul_le_mul_of_nonneg_left (ih (3::h) (w*381/400) (by linarith)) p.hd
      have e := mul_le_mul_of_nonneg_left (drift p) hw
      exact le_trans (add_le_add (add_le_add (add_le_add a b) c) d) (by linarith)

theorem false_positive (law : History → NullStep) (n : ℕ) :
    crossing law n [] 1 ≤ 1/20 :=
  bounded law n [] 1 zero_le_one

theorem all_horizons (law : History → NullStep) :
    (⨆ n : ℕ, crossing law n [] 1) ≤ 1/20 :=
  ciSup_le (false_positive law)

theorem root_bounds :
    (400:ℕ)*10^24 ≤ 401*998752338878^2 ∧
    (400:ℕ)*10^24 ≤ 397*1003771226457^2 ∧
    (400:ℕ)*10^24 ≤ 385*1019294382876^2 ∧
    (400:ℕ)*10^24 ≤ 381*1024631039158^2 := by decide +kernel

theorem robust_step {a b c d : ℝ} (mass : a+b+c+d = 1)
    (odd : b+d ≤ 0.244) (triple : c+d ≤ 0.001) (hc : 0 ≤ c) :
    998752338878*a + 1003771226457*b + 1019294382876*c +
      1024631039158*d ≤ 999997810000 := by
  linarith

end DeepThought.PhaseCalibration
end
