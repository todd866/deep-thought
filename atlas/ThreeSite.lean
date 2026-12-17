import ContinuousPulse
import CosineWindow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace DeepThought.ThreeSite
open ScalarResponse PulseReturn ContinuousPulse CosineWindow PulseNoise Real
noncomputable section

def mode (a b k l t : ℝ) := (a * wave k t + b * wave l t) / 3

def speed (k t : ℝ) := -sin (√k * t) * √k

theorem velocity (a b k l : ℝ) :
    deriv (mode a b k l) = fun t => (a * speed k t + b * speed l t) / 3 := by
  funext t
  have h (r : ℝ) : HasDerivAt (wave r) (speed r t) t := by
    unfold wave speed
    simpa using ((hasDerivAt_id' t).const_mul (√r)).cos
  exact ((((h k).const_mul a).add ((h l).const_mul b)).div_const 3).deriv

theorem acceleration (a b k l : ℝ) (hk : 0 ≤ k) (hl : 0 ≤ l) (t : ℝ) :
    iteratedDeriv 2 (mode a b k l) t =
      (a * (-k * wave k t) + b * (-l * wave l t)) / 3 := by
  rw [iteratedDeriv_succ', iteratedDeriv_one, velocity]
  have h (r : ℝ) (hr : 0 ≤ r) : HasDerivAt (speed r) (-r * wave r t) t := by
    have z := ((((hasDerivAt_id' t).const_mul (√r)).sin).neg).mul_const (√r)
    convert z using 1
    · rfl
    unfold wave
    rw [show -(cos (√r * t) * (√r * 1)) * √r = -(√r ^ 2) * cos (√r * t) by ring,
      Real.sq_sqrt hr]
  exact ((((h k hk).const_mul a).add ((h l hl).const_mul b)).div_const 3).deriv

def link (s : ℝ) : Link 1 := fun _ _ => s
def pulse : Fin 1 → ℝ := fun _ => 1

def path (s k l : ℝ) (i : Site 1) :=
  mode (if i.1 = 1 then s else 1) (if i.1 = 2 then 2 else if i.1 = 1 then -s else -1) k l

def network (s k l : ℝ) (choice : (s = 1 ∧ k = 1 ∧ l = 4) ∨
    (s = -1 ∧ k = 5 ∧ l = 2)) : Motion (link 1) (link 1) (link s) 3 pulse where
  q := path s k l
  smooth := by
    intro i
    unfold path mode wave
    fun_prop
  rest := by
    intro i
    rw [path, iteratedDeriv_one, velocity]
    simp [speed]
  start := by
    rintro ⟨i,j⟩
    fin_cases i <;> norm_num [path,mode,wave,launch,pulse]
  ode := by
    rintro ⟨i,j⟩
    funext t
    rw [action]
    simp only [act,Fintype.sum_prod_type,Fin.sum_univ_succ]
    rcases choice with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
      fin_cases i <;> fin_cases j <;>
      unfold path <;> rw [acceleration _ _ _ _ (by norm_num) (by norm_num)] <;>
      norm_num [mode,edge,link] <;> ring

def pos := network 1 1 4 (Or.inl ⟨rfl,rfl,rfl⟩)
def neg := network (-1) 5 2 (Or.inr ⟨rfl,rfl,rfl⟩)

theorem pos_trace (t : ℝ) : intensity pos 0 t = plus t ^ 2 := by
  simp [intensity,pos,network,path,mode,plus]
  ring

theorem neg_trace (t : ℝ) : intensity neg 0 t = minusAmp t ^ 2 := by
  simp [intensity,neg,network,path,mode,minusAmp]
  ring

theorem early {ι : Type*} (t : ι → ℝ) (window : ∀ i, 0 ≤ t i ∧ t i ≤ 1/20) :
    Ambiguous (fun i => intensity pos 0 (t i)) (fun i => intensity neg 0 (t i))
      (1/100000000) := by
  simp only [pos_trace,neg_trace]
  exact early_record t window

theorem late {ι : Type*} (t : ι → ℝ) (i : ι) (sample : t i = 1/10) :
    ¬ Ambiguous (fun j => intensity pos 0 (t j)) (fun j => intensity neg 0 (t j))
      (1/100000000) := by
  simp only [pos_trace,neg_trace]
  exact later_record t i sample

def cycle {ι : Type*} (W : ι → ι → ℝ) (a b c : ι) :=
  W a b * W b c * W c a

theorem cycle_invariant {ι : Type*} (W V : ι → ι → ℝ) (g : ι → ℝ)
    (nz : ∀ i, g i ≠ 0) (change : ∀ i j, V i j * g j = g i * W i j)
    (a b c : ι) : cycle V a b c = cycle W a b c := by
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (nz a) (nz b)) (nz c))
  calc
    _ = (V a b * g b) * (V b c * g c) * (V c a * g a) := by unfold cycle; ring
    _ = _ := by rw [change,change,change]; unfold cycle; ring

def generator (s : ℝ) := shifted (edge (link 1) (link 1) (link s)) 3

theorem triangle (s : ℝ) : cycle (generator s) (0,0) (1,0) (2,0) = s := by
  norm_num [cycle,generator,shifted,edge,delta,link]

theorem distinct (g : Site 1 → ℝ) (nz : ∀ i, g i ≠ 0) :
    ¬ ∀ i j, generator (-1) i j * g j = g i * generator 1 i j := by
  intro h
  have e := cycle_invariant _ _ g nz h (0,0) (1,0) (2,0)
  rw [triangle,triangle] at e
  norm_num at e

end
end DeepThought.ThreeSite
