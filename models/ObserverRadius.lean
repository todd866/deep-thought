import ObserverDamage
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace DeepThought.ObserverRadius
open ObserverCube
open ObserverNoiseless (sample samplePos)
open Real

theorem angle (n : ℕ) : sample n ≤ π/2 := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [sample]; linarith [pi_pos]

theorem range (b : ObserverCube.Code) (n : ℕ) : 0 ≤ trace b n ∧ trace b n ≤ 3 := by
  cases n with
  | zero =>
    rw [ObserverDither.peak]
    have a := (b 0).property.1
    have h := (b 0).property.2
    unfold digit
    constructor <;> linarith
  | succ n =>
    have pos := samplePos (n+1)
    have small : sin (sample (n+1)) ≤ 9/10 := by
      have h : 0 < sample n := by
        clear pos
        induction n with
        | zero => rw [sample]; positivity
        | succ n ih => rw [sample]; positivity
      have m := sin_le_sin_of_le_of_le_pi_div_two
        (show -(π/2) ≤ sample (n+1) by rw [sample]; linarith [pi_pos])
        (show π/4 ≤ π/2 by linarith [pi_pos])
        (show sample (n+1) ≤ π/4 by rw [sample]; linarith [angle n])
      rw [sin_pi_div_four] at m
      nlinarith [sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
    have a := abs_le.mp (bounded b (sample (n+1))).2
    unfold trace signal
    constructor
    · exact mul_nonneg pos.le (by linarith)
    · nlinarith [mul_le_mul_of_nonneg_left a.2 pos.le]

theorem count (S r : ℝ) (lo : 0 ≤ S) (hi : S ≤ 3) (radius : 87/13 ≤ r)
    (k : ℕ) (bound : |(k:ℝ) - 29*((r+S)/(2*r))| < 1) : 14 ≤ k ∧ k ≤ 21 := by
  have pos : 0 < r := by linarith
  have h : 14 ≤ 29*((r+S)/(2*r)) := by field_simp; linarith
  have g : 29*((r+S)/(2*r)) ≤ 21 := by field_simp; linarith
  obtain ⟨a,b⟩ := abs_lt.mp bound
  have p : (13:ℝ) < k := by linarith
  have q : (k:ℝ) < 22 := by linarith
  have u : 13 < k := by exact_mod_cast p
  have v : k < 22 := by exact_mod_cast q
  omega

theorem overlap (r : ℝ) (lo : 3 ≤ r) (hi : r < 87/13) :
    29*((r+1)/(2*r)) < 20 ∧ 21 < 29*((r+3)/(2*r)) := by
  have pos : 0 < r := by linarith
  constructor <;> field_simp <;> linarith

end DeepThought.ObserverRadius
