import EnergyTail
import SparseEar

namespace DeepThought.CollectiveRead
open Complex DeepThought.MovingBlindSpot DeepThought.ReturnClock
open DeepThought.ClockPrecision DeepThought.EnergyTail DeepThought.SparseEar
noncomputable section

def time (d s : ℝ) := 2*s/(6+2*d^2)
def coeff (z : Phases ℕ) (j : ℕ) : ℂ := amp j * (z j).val
def raw (d : ℝ) (z : Phases ℕ) (t : ℝ) :=
  ∑' j, evolve t (ringState j d (z j).val) 1

theorem finiteSignal (z : Phases ℕ) : Summable (coeff z) := by
  apply envelope
  intro k
  rw [coeff,norm_mul,(z k).property,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (pos _),amp]

theorem factor (d : ℝ) (z : Phases ℕ) (s : ℝ) (j : ℕ) :
    evolve (time d s) (ringState j d (z j).val) 1 =
      ((1-d:ℂ) * phase 4 (time d s)) * (coeff z j * tone s j) := by
  have h := energy j d (z j).val (z j).property
  unfold power at h
  have e : rate (ringState j d (z j).val) * time d s = time d s + 2*s/4^j := by
    rw [show rate (ringState j d (z j).val) = 1 + (1/4:ℝ)^j * (6+2*d^2) by linarith,
      add_mul,one_mul,time,div_pow,one_pow]
    have hn : 0 < 6+2*d^2 := by positivity
    field_simp
  have f : phase 4 (2*s/4^j) = tone s j := by
    rw [phase,tone]
    congr 1
    push_cast
    ring
  rw [evolve,flow,e,DeepThought.MovingBlindSpot.add,f]
  change ((amp j:ℂ) * ((1-d:ℂ)*(z j).val)) * (_ ^ (1:ℕ)) = _
  rw [coeff]
  ring

theorem converges (d : ℝ) (z : Phases ℕ) (s : ℝ) :
    Summable (fun j => evolve (time d s) (ringState j d (z j).val) 1) := by
  simp_rw [factor]
  exact (audible _ (finiteSignal z) s).mul_left _

theorem aggregate (d : ℝ) (z : Phases ℕ) (s : ℝ) :
    raw d z (time d s) = ((1-d:ℂ)*phase 4 (time d s)) * hear (coeff z) s := by
  unfold raw hear
  simp_rw [factor]
  rw [tsum_mul_left]

theorem recoverAll (d : ℝ) (cap : d < 1) (z w : Phases ℕ)
    (start : raw d z 0 = raw d w 0)
    (reads : ∀ k : ℕ, raw d z (time d (4^k)) = raw d w (time d (4^k))) : z = w := by
  have cancel (s : ℝ) (e : raw d z (time d s) = raw d w (time d s)) :
      hear (coeff z) s = hear (coeff w) s := by
    rw [aggregate,aggregate] at e
    have h : (1:ℂ) - d ≠ 0 := by exact_mod_cast (sub_pos.mpr cap).ne'
    exact mul_left_cancel₀ (mul_ne_zero h (by simp [phase])) e
  have eq := identify _ _ (finiteSignal z) (finiteSignal w)
    (cancel 0 (by simpa [time] using start)) (fun k => cancel _ (reads k))
  funext j
  exact Subtype.ext (mul_left_cancel₀ (ofReal_ne_zero.mpr (pos j).ne') (congrFun eq j))
end
end DeepThought.CollectiveRead
