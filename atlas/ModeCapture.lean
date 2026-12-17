import PrimeCapture
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace DeepThought.ModeCapture
open Real PrimeCapture Filter
open scoped Topology
noncomputable section

-- Only the restriction to [0,1] enters the measurements.
abbrev State := ℝ → ℝ × ℝ
def spin (t : ℝ) (f : State) : State := fun x =>
  let φ := x*(t*π)
  (cos φ * (f x).1 - sin φ * (f x).2, sin φ * (f x).1 + cos φ * (f x).2)

def wave (r t : ℝ) : State := spin t (fun _ => (r,0))
def sq (f : State) (x : ℝ) := (f x).1^2 + (f x).2^2
def energy (f : State) := ∫ x in (0:ℝ)..1, sq f x

theorem compose (s t : ℝ) (f : State) : spin s (spin t f) = spin (s+t) f := by
  funext x
  simp only [spin,add_mul,mul_add,cos_add,sin_add]
  congr 1 <;> ring

theorem inverse (t : ℝ) (f : State) : spin (-t) (spin t f) = f := by
  rw [compose,neg_add_cancel]
  funext x
  simp [spin]

theorem preserved (t : ℝ) (f : State) (x : ℝ) : sq (spin t f) x = sq f x := by
  simp only [spin,sq]
  linear_combination ((f x).1^2 + (f x).2^2) * Real.sin_sq_add_cos_sq (x*(t*π))

theorem total (r t : ℝ) : energy (wave r t) = r^2 := by
  simp only [energy,wave,preserved]
  simp [sq]

def coefficient (f : State) (k : ℕ) :=
  ∫ x in (0:ℝ)..1, (spin (-(k:ℝ)) f x).1

theorem spectrum (r : ℝ) (n k : ℕ) :
    coefficient (wave r n) k = if n = k then r else 0 := by
  unfold coefficient wave
  rw [compose]
  by_cases h : n = k
  · subst n
    simp [spin]
  rw [ite_eq_right h]
  have d : (-(k:ℝ) + n)*π ≠ 0 :=
    mul_ne_zero (by rw [neg_add_eq_sub]; exact sub_ne_zero.mpr (by exact_mod_cast h)) pi_ne_zero
  have z : sin ((-(k:ℝ) + n)*π) = 0 := by
    simpa using Real.sin_int_mul_pi (-(k:ℤ) + n)
  simp only [spin,mul_zero,sub_zero]
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_comp_mul_right cos d,integral_cos]
  simp [z]

def readout (v : ℝ) (f : State) := ∑' k : ℕ, coefficient f k * exp (-(v*k))

theorem observed (v r : ℝ) (n : ℕ) : readout v (wave r n) = weight r v n := by
  unfold readout
  rw [tsum_eq_single n]
  · simp [spectrum,weight]
  · intro k h
    simp [spectrum,Ne.symm h]

theorem capture (a b v r : ℝ) (n : ℕ) :
    2*arctan (blend a b (readout v (wave r n))) = angle a b r v n := by
  rw [observed,angle]

theorem blind (r s : ℝ) (K n : ℕ) (late : K < n) :
    ∀ k ≤ K, coefficient (wave r n) k = coefficient (wave s n) k := by
  intro k hk
  simp [spectrum,show n ≠ k by omega]

def gradSq (f : State) (x : ℝ) :=
  (deriv (fun y => (f y).1) x)^2 + (deriv (fun y => (f y).2) x)^2

theorem gradient (r t x : ℝ) : gradSq (wave r t) x = r^2 * (t*π)^2 := by
  have h := (hasDerivAt_id' x).mul_const (t*π)
  simp only [gradSq,wave,spin,mul_zero,sub_zero,add_zero]
  rw [(h.cos.mul_const r).deriv,(h.sin.mul_const r).deriv]
  linear_combination r^2 * (t*π)^2 * Real.sin_sq_add_cos_sq (x*(t*π))

theorem distance (r s t : ℝ) : energy (wave r t - wave s t) = (r-s)^2 := by
  rw [show wave r t - wave s t = wave (r-s) t by
        funext x; simp [wave,spin,mul_sub],total]

theorem matched (r : ℝ) (n : ℕ) : coefficient (wave r n) n = r := by
  simp [spectrum]

theorem finite_sensor (v r : ℝ) (K n : ℕ) :
    (∑ k ∈ Finset.range K, coefficient (wave r n) k * exp (-(v*k))) =
      if n < K then weight r v n else 0 := by
  simp [spectrum,ite_mul,Finset.sum_ite_eq,weight]

theorem settles (a b v r : ℝ) (hv : 0 < v) :
    Tendsto (fun n : ℕ => 2*arctan (blend a b (readout v (wave r n))))
      atTop (𝓝 (2*arctan a)) := by
  simp_rw [capture]
  exact (PrimeCapture.limit a b r v hv).comp tendsto_natCast_atTop_atTop

theorem grid_alias (r : ℝ) (N j : ℕ) (hN : 0 < N) (t : ℝ) :
    wave r (t+2*N) (j/N) = wave r t (j/N) := by
  have hn : (N:ℝ) ≠ 0 := by positivity
  have e : (j:ℝ)/N*((t+2*N)*π) = j/N*(t*π)+j*(2*π) := by
    field_simp
  simp only [wave,spin,e,Real.cos_add_nat_mul_two_pi,Real.sin_add_nat_mul_two_pi]

theorem grid_misses_growth (r : ℝ) (hr : r ≠ 0) (N : ℕ) (hN : 0 < N) :
    (∀ j : ℕ, wave r (2*N) (j/N) = wave r 0 (j/N)) ∧
    gradSq (wave r 0) 0 < gradSq (wave r (2*N)) 0 := by
  constructor
  · intro j
    simpa using grid_alias r N j hN 0
  · rw [gradient,gradient,zero_mul,zero_pow (by decide : 2 ≠ 0),mul_zero]
    positivity

end
end DeepThought.ModeCapture
