import ScatterShell
import Mathlib.Topology.Homotopy.Contractible

/-! Open up the first coordinate of a square-summable sequence without
changing its mass. A transfer between adjacent slots starts only after
the next slot has been vacated. Each coordinate is a continuous function
of two neighbouring inputs and time. -/
namespace DeepThought.ScatterSlide
open ScatterShell
noncomputable section

def shift (v : Scalar) : Scalar
  | 0 => 0
  | n+1 => v n

theorem finite_shift {v : Scalar} (h : ScatterShell.Finite v) :
    ScatterShell.Finite (shift v) := (summable_nat_add_iff 1).mp h

theorem mass_shift {v : Scalar} (h : ScatterShell.Finite v) : mass (shift v) = mass v := by
  rw [mass, Summable.tsum_eq_zero_add (finite_shift h)]
  simp [shift, mass]

def shifted (q : ℝ) : C(↥(shell q), ↥(shell q)) where
  toFun p := ⟨(shift p.val.1, p.val.2), finite_shift p.property.1, p.property.2.1,
    by rw [mass_shift p.property.1, p.property.2.2]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ (by fun_prop)) _
    refine continuous_pi fun n => ?_
    cases n <;> simp only [shift] <;> fun_prop

/-- For slot n, transfer during [1/(n+2), 1/(n+1)]. -/
def part (t : unitInterval) (n : ℕ) : ℝ :=
  min 1 (max 0 (((n:ℝ)+1) * (((n:ℝ)+2) * t.val - 1)))

private theorem lower (t : unitInterval) (n : ℕ) : 0 ≤ part t n :=
  le_min zero_le_one (le_max_left _ _)

private theorem upper (t : unitInterval) (n : ℕ) : part t n ≤ 1 := min_le_left _ _

private theorem full (t : unitInterval) (n : ℕ) (h : 1 ≤ ((n:ℝ)+1)*t.val) :
    part t n = 1 := by
  unfold part
  apply min_eq_left
  apply le_max_of_le_right
  have e := mul_le_mul_of_nonneg_left h (show 0 ≤ (n:ℝ)+2 by positivity)
  linarith

private theorem separate (t : unitInterval) (n : ℕ) :
    part t n = 0 ∨ part t (n+1) = 1 := by
  rcases le_total (((n:ℝ)+2)*t.val) 1 with h | h
  · left
    have e := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (n:ℝ)+1 by positivity) (sub_nonpos.mpr h)
    simp [part, max_eq_left e]
  · right
    apply full
    push_cast
    linarith

def stay (t : unitInterval) (v : Scalar) : Scalar := fun n => √(1 - part t n) * v n
def move (t : unitInterval) (v : Scalar) : Scalar := fun n => √(part t n) * v n

def sweep (t : unitInterval) (v : Scalar) : Scalar := stay t v + shift (move t v)

private theorem split (t : unitInterval) (v : Scalar) (n : ℕ) :
    (stay t v n)^2 + (move t v n)^2 = (v n)^2 := by
  rw [stay, move, mul_pow, mul_pow, Real.sq_sqrt (sub_nonneg.mpr (upper _ _)),
    Real.sq_sqrt (lower _ _)]
  ring

private theorem disjoint (t : unitInterval) (v : Scalar) (n : ℕ) :
    (sweep t v n)^2 = (stay t v n)^2 + (shift (move t v) n)^2 := by
  cases n with
  | zero => simp [sweep, shift]
  | succ n =>
    rcases separate t n with h | h <;> simp [sweep, shift, move, stay, h]

theorem conserve (t : unitInterval) {v : Scalar} (hv : ScatterShell.Finite v) :
    ScatterShell.Finite (sweep t v) ∧ mass (sweep t v) = mass v := by
  have hs : ScatterShell.Finite (stay t v) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n =>
      (le_add_of_nonneg_right (sq_nonneg _)).trans (split t v n).le) hv
  have hm : ScatterShell.Finite (move t v) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n =>
      (le_add_of_nonneg_left (sq_nonneg _)).trans (split t v n).le) hv
  constructor
  · simp only [ScatterShell.Finite, disjoint]
    exact Summable.add hs (finite_shift hm)
  · unfold mass
    simp only [disjoint]
    have he := mass_shift hm
    unfold mass at he
    rw [Summable.tsum_add hs (finite_shift hm), he, ← Summable.tsum_add hs hm]
    simp only [split]

private theorem zero (v : Scalar) : sweep 0 v = v := by
  have e (n : ℕ) : part 0 n = 0 := by
    have h : ((n:ℝ)+1) * (((n:ℝ)+2) * (0 : unitInterval).val - 1) ≤ 0 := by
      simp
      linarith
    rw [part, max_eq_left h, min_eq_right zero_le_one]
  funext n
  cases n <;> simp [sweep, shift, stay, move, e]

private theorem one (v : Scalar) : sweep 1 v = shift v := by
  have e (n : ℕ) : part 1 n = 1 := full _ _ (by simp)
  funext n
  cases n <;> simp [sweep, shift, stay, move, e]

theorem slide (q : ℝ) : (ContinuousMap.id ↥(shell q)).Homotopic (shifted q) := by
  refine ⟨{ toFun := fun p =>
    ⟨(sweep p.1 p.2.val.1, p.2.val.2), (conserve p.1 p.2.property.1).1,
      p.2.property.2.1, by rw [(conserve p.1 p.2.property.1).2, p.2.property.2.2]⟩
            continuous_toFun := ?_
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · refine Continuous.subtype_mk (Continuous.prodMk ?_ (by fun_prop)) _
    refine continuous_pi fun n => ?_
    cases n <;> simp only [sweep, Pi.add_apply, shift, stay, move, part] <;> fun_prop
  · intro p
    exact Subtype.ext (Prod.ext (zero _) rfl)
  · intro p
    exact Subtype.ext (Prod.ext (one _) rfl)

end
end DeepThought.ScatterSlide
