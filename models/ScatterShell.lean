import ScatterArc
import Mathlib.Analysis.SpecificLimits.Basic

/-! The shell constrains the sum of squared amplitudes of two scalar
sequences. Its topology is inherited from the product of real lines. -/
namespace DeepThought.ScatterShell
open ScatterArc
noncomputable section

abbrev Scalar := ℕ → ℝ
abbrev Pair := Scalar × Scalar

def Finite (v : Scalar) : Prop := Summable (fun n => (v n)^2)

def mass (v : Scalar) : ℝ := ∑' n, (v n)^2

def shell (q : ℝ) : Set Pair := {p | Finite p.1 ∧ Finite p.2 ∧ mass p.1 + mass p.2 = q}

theorem finite_zero : Finite 0 := by simp [Finite]

theorem mass_zero : mass 0 = 0 := by simp [mass]

theorem mass_nonneg (v : Scalar) : 0 ≤ mass v := tsum_nonneg (fun _ => sq_nonneg _)

/-- Summability matters because an unsummable series has formal sum zero. -/
theorem mass_eq_zero {v : Scalar} (hv : Finite v) : mass v = 0 ↔ v = 0 := by
  constructor
  · intro h
    funext n
    have he : (v n)^2 ≤ mass v := Summable.le_tsum hv n (fun _ _ => sq_nonneg _)
    rw [h] at he
    exact sq_eq_zero_iff.mp (le_antisymm he (sq_nonneg _))
  · rintro rfl
    exact mass_zero

theorem zero : shell 0 = {0} := by
  ext p
  constructor
  · rintro ⟨ha, hb, he⟩
    have h₁ : mass p.1 = 0 := by linarith [mass_nonneg p.1, mass_nonneg p.2]
    have h₂ : mass p.2 = 0 := by linarith
    exact Prod.ext ((mass_eq_zero ha).mp h₁) ((mass_eq_zero hb).mp h₂)
  · rintro rfl
    exact ⟨finite_zero, finite_zero, by simp [mass_zero]⟩

def weight (q : ℝ) (n : ℕ) : ℝ := Real.sqrt (q/2 * (1/2 : ℝ)^n)

def series (q : ℝ) (p : ℕ → Dial) : Pair :=
  (fun n => weight q n * arc (p n) false, fun n => weight q n * arc (p n) true)

/-- Every setting allocates exactly the same squared amplitude to cell n. -/
theorem cell {q : ℝ} (hq : 0 ≤ q) (p : ℕ → Dial) (n : ℕ) :
    ((series q p).1 n)^2 + ((series q p).2 n)^2 = q/2 * (1/2 : ℝ)^n := by
  have hu := unit (p n)
  rw [ScatterGate.sq, Fintype.sum_bool, add_comm] at hu
  simp only [series, mul_pow, ← mul_add, hu, mul_one, weight]
  exact Real.sq_sqrt (by positivity)

theorem series_mem {q : ℝ} (hq : 0 ≤ q) (p : ℕ → Dial) : series q p ∈ shell q := by
  have h : HasSum (fun n => ((series q p).1 n)^2 + ((series q p).2 n)^2) q := by
    simp only [cell hq]
    have hg := hasSum_geometric_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num)
    convert hg.mul_left (q/2) using 1
    norm_num
  have a : Finite (series q p).1 :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun _ => le_add_of_nonneg_right (sq_nonneg _)) h.summable
  have b : Finite (series q p).2 :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun _ => le_add_of_nonneg_left (sq_nonneg _)) h.summable
  exact ⟨a, b, (Summable.tsum_add a b).symm.trans h.tsum_eq⟩

theorem nonempty_iff (q : ℝ) : (shell q).Nonempty ↔ 0 ≤ q := by
  constructor
  · rintro ⟨p, _, _, he⟩
    rw [← he]
    exact add_nonneg (mass_nonneg _) (mass_nonneg _)
  · intro hq
    exact ⟨_, series_mem hq (fun _ => ⟨0, le_rfl, zero_le_one⟩)⟩

def cube {q : ℝ} (hq : 0 < q) (p : ℕ → Dial) : ↥(shell q) :=
  ⟨series q p, series_mem hq.le p⟩

/-- Each positive shell contains a closed copy of the Hilbert cube.
The first sequence alone recovers all the individual dial settings. -/
theorem embedding {q : ℝ} (hq : 0 < q) : Topology.IsClosedEmbedding (cube hq) := by
  have side (i : Bool) : Continuous (fun p : ℕ → Dial => fun n => weight q n * arc (p n) i) := by
    refine continuous_pi fun n => ?_
    exact continuous_const.mul ((continuous_apply i).comp (continuous_arc.comp (continuous_apply n)))
  have hs : Continuous (series q) := (side false).prodMk (side true)
  have hc : Continuous (cube hq) := hs.subtype_mk (series_mem hq.le)
  apply hc.isClosedEmbedding
  intro p r he
  funext n
  have e := congrArg (fun x : ↥(shell q) => x.val.1 n) he
  change weight q n * ((p n).val / 2) = weight q n * ((r n).val / 2) at e
  have hw : 0 < weight q n := Real.sqrt_pos.mpr (by positivity)
  have h := mul_left_cancel₀ hw.ne' e
  exact Subtype.ext (by linarith)

end
end DeepThought.ScatterShell
