import ThreeSite

namespace DeepThought.PairedLoop
open ScalarResponse PulseReturn ContinuousPulse CosineWindow PulseNoise ThreeSite
noncomputable section

def block (r : ℝ) : Link 2 := fun i j => 1/4 + (if i = j then r else -r)/2
def drive (p : ℝ) (j : Fin 2) : ℝ := if j = 0 then 1 else p
def K (r : ℝ) := shifted (edge (block 1) (block 1) (block r)) 3

def orbit (p s k l : ℝ) (i : Site 2) :=
  mode (drive p i.2 * (if i.1 = 1 then s else 1))
    (drive p i.2 * (if i.1 = 2 then 2 else if i.1 = 1 then -s else -1)) k l

def paired (r p s k l : ℝ) (choice :
    (p = 1 ∧ s = 1 ∧ k = 2 ∧ l = 7/2) ∨
    (r = 1 ∧ p = -1 ∧ s = 1 ∧ k = 1 ∧ l = 4) ∨
    (r = -1 ∧ p = -1 ∧ s = -1 ∧ k = 5 ∧ l = 2)) :
    Motion (block 1) (block 1) (block r) 3 (drive p) where
  q := orbit p s k l
  smooth := by
    intro i
    unfold orbit mode wave
    fun_prop
  rest := by
    intro i
    rw [orbit, iteratedDeriv_one, velocity]
    simp [speed]
  start := by
    rintro ⟨i,j⟩
    fin_cases i <;> norm_num [orbit,mode,wave,launch]; ring
  ode := by
    rintro ⟨i,j⟩
    funext t
    rw [action]
    simp only [act,Fintype.sum_prod_type,Fin.sum_univ_succ]
    rcases choice with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ <;>
      fin_cases i <;> fin_cases j <;>
      unfold orbit <;> rw [acceleration _ _ _ _ (by norm_num) (by norm_num)] <;>
      norm_num [mode,edge,block,drive] <;> ring

def same (r : ℝ) := paired r 1 1 2 (7/2) (Or.inl ⟨rfl,rfl,rfl,rfl⟩)
def oppositeP := paired 1 (-1) 1 1 4 (Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl,rfl⟩))
def oppositeM := paired (-1) (-1) (-1) 5 2 (Or.inr (Or.inr ⟨rfl,rfl,rfl,rfl,rfl⟩))

theorem identical (r u : ℝ) : (same r).q = (same u).q := rfl

theorem loop_value (r : ℝ) :
    cycle (K r) (0,0) (1,0) (2,0) = (3/4)^2 * (1/4 + r/2) := by
  norm_num [cycle,K,shifted,edge,delta,block]

theorem identifiable (r u : ℝ) (g : Site 2 → ℝ) (nz : ∀ i, g i ≠ 0)
    (change : ∀ i j, K u i j * g j = g i * K r i j) : u = r := by
  have e := cycle_invariant _ _ g nz change (0,0) (1,0) (2,0)
  rw [loop_value,loop_value] at e
  linarith

theorem probeP (t : ℝ) : intensity oppositeP 0 t = plus t ^ 2 := by
  simp [intensity,oppositeP,paired,orbit,drive,mode,plus]
  ring

theorem probeM (t : ℝ) : intensity oppositeM 0 t = minusAmp t ^ 2 := by
  simp [intensity,oppositeM,paired,orbit,drive,mode,minusAmp]
  ring

theorem separated {ι : Type*} (t : ι → ℝ) (i : ι) (sample : t i = 1/10) :
    ¬ Ambiguous (fun j => intensity oppositeP 0 (t j)) (fun j => intensity oppositeM 0 (t j))
      (1/100000000) := by
  simp only [probeP,probeM]
  exact later_record t i sample

def summaryStat (J : Fin 2 → ℝ → ℝ) : ℝ :=
  (iteratedDeriv 6 (J 0) 0 + 30 * iteratedDeriv 4 (J 0) 0 +
   iteratedDeriv 6 (J 1) 0 + 30 * iteratedDeriv 4 (J 1) 0) / 30

variable {r u : ℝ} {f : Fin 2 → ℝ}
abbrev Run (r : ℝ) (f : Fin 2 → ℝ) := Motion (block 1) (block 1) (block r) 3 f

theorem summary_formula (M : Run r f) :
    summaryStat (intensity M) = (f 0 + f 1)^2/16 + r*(f 0 - f 1)^2/2 := by
  unfold summaryStat
  rw [fourth, fourth, intensity, intensity, readout M, readout M]
  norm_num [act, Fin.sum_univ_succ, block]
  ring

theorem sensitivity (M : Run r f) (N : Run u f) :
    summaryStat (intensity M) - summaryStat (intensity N) =
      (r-u)*(f 0 - f 1)^2/2 := by
  rw [summary_formula,summary_formula]
  ring

theorem asymmetric (M : Run r f) (N : Run u f) (input : f 0 ≠ f 1)
    (obs : intensity M = intensity N) : r = u := by
  by_contra ne
  have h := sensitivity M N
  rw [obs, sub_self] at h
  exact (div_ne_zero (mul_ne_zero (sub_ne_zero.mpr ne)
    (pow_ne_zero 2 (sub_ne_zero.mpr input))) (by norm_num)) h.symm

theorem channel_difference (M : Run r f) :
    iteratedDeriv 4 (intensity M 0) 0 - iteratedDeriv 4 (intensity M 1) 0 =
      3*r*(f 0 + f 1)*(f 0 - f 1) := by
  rw [fourth,fourth]
  norm_num [act, Fin.sum_univ_succ, block]
  ring

end
end DeepThought.PairedLoop
