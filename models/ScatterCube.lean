import ScatterArc
import ScatterConsensus

/-! One nonconstant, uniformly separated sign record hides an embedded
Hilbert cube. Every dial changes a future analogue reading. Every input
cell has a prescribed squared amplitude, independently of its dial. -/
namespace DeepThought.ScatterCube
open Function ScatterGate ScatterLine ScatterConsensus ScatterArc
noncomputable section

abbrev Cube := ℕ → Dial

def initial : Vec Bool := fun i => if i then -3 else 7

def tape (p : Cube) : Line Bool := fun n i => (1/2 : ℝ)^n * arc (p n) i

def seed (p : Cube) : State Bool := (initial, tape p, 0)

def trace (p : Cube) (n : ℕ) : ℝ := (step^[n] (seed p)).1 true

theorem cell (p : Cube) (n : ℕ) : ScatterGate.sq (tape p n) = (1/4 : ℝ)^n := by
  unfold ScatterGate.sq tape
  simp only [mul_pow, ← Finset.mul_sum]
  rw [show ∑ i, (arc (p n) i)^2 = 1 from unit (p n), mul_one,
    ← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

theorem budget (p : Cube) : FiniteEnergy (seed p) ∧ total (seed p) = 178/3 := by
  have h : HasSum (fun n => ScatterGate.sq (tape p n)) (4/3 : ℝ) := by
    simp only [cell]
    convert hasSum_geometric_of_lt_one (r := (1/4 : ℝ)) (by norm_num) (by norm_num) using 1
    norm_num
  have ho : finiteLine (0 : Line Bool) := by simp [finiteLine, ScatterGate.sq]
  have hs : stored (tape p) = 4/3 := h.tsum_eq
  have hz : stored (0 : Line Bool) = 0 := by simp [stored, ScatterGate.sq]
  refine ⟨⟨h.summable, ho⟩, ?_⟩
  norm_num [seed, total, hs, hz, ScatterGate.sq, initial]

/-- The past assembly and all outgoing cells agree at every backward time. -/
theorem past (p q : Cube) (n : ℕ) :
    (undo^[n] (seed p)).1 = (undo^[n] (seed q)).1 ∧
    (undo^[n] (seed p)).2.2 = (undo^[n] (seed q)).2.2 := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    simp only [iterate_succ_apply', undo, ih.1, ih.2, and_self]

private theorem centre (p : Cube) : avg (seed p).1 = 2 := by norm_num [avg, seed, initial]

theorem update (p : Cube) (n : ℕ) : trace p (n+1) - 2 =
    3/5 * (trace p n - 2) + 4/5 * ((1/2 : ℝ)^n * err (arc (p n)) true) := by
  have h := recurrence (seed p) true n
  simp only [err, mean, centre] at h
  unfold trace
  rw [h]
  change _ + 4/5 * (tape p n true - avg (tape p n)) = _
  simp only [avg, tape, ← Finset.mul_sum, err]
  ring

theorem bounds (p : Cube) (n : ℕ) :
    2 - 5 * (3/5 : ℝ)^n ≤ trace p n ∧ trace p n ≤ 3 := by
  induction n with
  | zero => rw [show trace p 0 = -3 by rfl]; norm_num
  | succ n ih =>
    have hp := ScatterArc.positive (p n)
    have ht : 0 ≤ (1/2 : ℝ)^n := by positivity
    have hu : (1/2 : ℝ)^n * err (arc (p n)) true ≤ 1/2 :=
      (mul_le_of_le_one_left hp.le (pow_le_one₀ (by norm_num) (by norm_num))).trans (half _)
    rw [pow_succ]
    constructor <;> linarith [update p n, mul_nonneg ht hp.le]

/-- One visible coordinate is always positive. The other is negative
for two ticks, then positive forever. Every sign has margin at least 1/5. -/
theorem record (p : Cube) (n : ℕ) :
    1 ≤ (step^[n] (seed p)).1 false ∧
    (if n < 2 then trace p n ≤ -1/5 else 1/5 ≤ trace p n) := by
  have h := bounds p n
  have sum := card_avg (step^[n] (seed p)).1
  rw [mean, centre, Fintype.sum_bool] at sum
  change _ = trace p n + _ at sum
  norm_num at sum
  refine ⟨by linarith, ?_⟩
  split
  · have h0 : trace p 0 = -3 := rfl
    have h1 := update p 0
    rw [pow_zero, one_mul] at h1
    have cases : n = 0 ∨ n = 1 := by omega
    rcases cases with rfl | rfl <;> linarith [half (p 0)]
  · have le : (3/5 : ℝ)^n ≤ (3/5 : ℝ)^2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith

/-- The complete analogue future of the one coordinate determines the dials. -/
theorem recover : Injective trace := by
  intro p q eq
  funext n
  apply ScatterArc.injective
  have h := update p n
  rw [eq] at h
  have e : (1/2 : ℝ)^n * err (arc (p n)) true = (1/2 : ℝ)^n * err (arc (q n)) true := by
    linarith [update q n]
  exact mul_left_cancel₀ (by positivity : (1/2 : ℝ)^n ≠ 0) e

theorem embedding : Topology.IsClosedEmbedding seed := by
  have ht : Continuous tape := by
    refine continuous_pi fun n => continuous_pi fun i => ?_
    exact continuous_const.mul ((continuous_apply i).comp (continuous_arc.comp (continuous_apply n)))
  have hc : Continuous seed := continuous_const.prodMk (ht.prodMk continuous_const)
  apply hc.isClosedEmbedding
  intro p q h
  apply recover
  funext n
  rw [trace, trace, h]

theorem trace_embedding : Topology.IsClosedEmbedding trace := by
  apply Continuous.isClosedEmbedding _ recover
  apply continuous_pi
  intro n
  induction n with
  | zero => exact continuous_const (y := (-3 : ℝ))
  | succ n ih =>
    have ha : Continuous (fun p : Cube => err (arc (p n)) true) := by
      simp only [coordinate]
      fun_prop
    have h (p : Cube) := sub_eq_iff_eq_add.mp (update p n)
    simp only [h]
    fun_prop

end
end DeepThought.ScatterCube
