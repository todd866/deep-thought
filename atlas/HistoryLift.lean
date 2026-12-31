import Mathlib

namespace DeepThought.HistoryLift

open MeasureTheory

/- A finite record can partition an arbitrary measured space. No uniform
   distribution on its individual points is required. -/

-- A symmetric starting point is stronger than a symmetric ensemble.
theorem identical_start {Ω : Type*} (step mirror : Ω → Ω)
    (comm : Function.Commute step mirror) (x : Ω) (fixed : mirror x = x)
    (n : ℕ) : mirror (step^[n] x) = step^[n] x := by
  rw [← comm.iterate_left n x, fixed]

theorem geometric (n : ℕ) :
    (∑ j ∈ Finset.range n, (2/3 : ℝ)^j) = 3 * (1 - (2/3 : ℝ)^n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

-- An advice value chooses a whole reference-preserving evolution.
-- Each value may be correlated with the input in any way.
theorem lift_bound {Ω A : Type*} [MeasurableSpace Ω] [Fintype A]
    (μ : Measure Ω) [IsFiniteMeasure μ] (height : Ω → ℕ) (cap k : ℕ)
    (bounded : ∀ x, height x ≤ cap)
    (levels : ∀ j, MeasurableSet {x | height x = j})
    (ground : 0 < μ.real {x | height x = 0})
    (thermal : ∀ j ≤ cap, μ.real {x | height x = j} =
      (2/3 : ℝ)^j * μ.real {x | height x = 0})
    (run : A → Ω → Ω) (preserve : ∀ a, MeasurePreserving (run a) μ μ)
    (advice : Ω → A) :
    μ.real {x | height x = 0 ∧ k ≤ height (run (advice x) x)} /
        μ.real {x | height x = 0} ≤
          (Fintype.card A : ℝ) * (3 * (2/3 : ℝ)^k) := by
  let L := fun j => {x | height x = j}
  let S := {x | height x = 0 ∧ k ≤ height (run (advice x) x)}
  let B := fun a j => run a ⁻¹' L j
  let I := Finset.Ico k (cap + 1)
  let T := fun a => ⋃ j ∈ I, B a j
  have sub : S ⊆ ⋃ a ∈ (Finset.univ : Finset A), T a := by
    intro x hx
    refine Set.mem_iUnion₂.mpr ⟨advice x, Finset.mem_univ _, ?_⟩
    exact Set.mem_iUnion₂.mpr ⟨_, Finset.mem_Ico.mpr
      ⟨hx.2, Nat.lt_succ_of_le (bounded _)⟩, rfl⟩
  have hgeom : (∑ j ∈ I, (2/3 : ℝ)^j) ≤ 3 * (2/3 : ℝ)^k := by
    by_cases le : k ≤ cap + 1
    · unfold I
      rw [Finset.sum_Ico_eq_sub _ le, geometric, geometric]
      linarith [show (0:ℝ) ≤ (2/3 : ℝ)^(cap + 1) by positivity]
    · have hempty : I = ∅ := Finset.Ico_eq_empty_of_le (by omega)
      rw [hempty, Finset.sum_empty]
      positivity
  have one (a : A) : μ.real (T a) ≤ 3 * (2/3 : ℝ)^k * μ.real (L 0) := by
    calc
      _ ≤ ∑ j ∈ I, μ.real (B a j) := measureReal_biUnion_finset_le I (B a)
      _ = ∑ j ∈ I, (2/3 : ℝ)^j * μ.real (L 0) := by
        apply Finset.sum_congr rfl
        intro j hj
        exact ((preserve a).measureReal_preimage (levels j).nullMeasurableSet).trans
          (thermal j (Nat.le_of_lt_succ (Finset.mem_Ico.mp hj).2))
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right hgeom ground.le
  apply (div_le_iff₀ ground).mpr
  calc
    _ ≤ μ.real (⋃ a ∈ (Finset.univ : Finset A), T a) := measureReal_mono sub (measure_ne_top μ _)
    _ ≤ ∑ a, μ.real (T a) := measureReal_biUnion_finset_le Finset.univ T
    _ ≤ ∑ _a : A, 3 * (2/3 : ℝ)^k * μ.real (L 0) :=
      Finset.sum_le_sum fun a _ => one a
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← mul_assoc]

abbrev Word := Bool × Bool × Bool × Bool

def advance (d b : Bool) (p : Word) : Word :=
  (d ^^ b, p.1 ^^ b, p.2.1 ^^ b, p.2.2.1 ^^ b)

def scatter (d : Bool) (v : Word × Bool) : Word × Bool :=
  (advance d v.2 v.1, v.1.2.2.2)

def gather (d : Bool) (v : Word × Bool) : Word × Bool :=
  let b := d ^^ v.1.1
  ((v.1.2.1 ^^ b, v.1.2.2.1 ^^ b, v.1.2.2.2 ^^ b, v.2), b)

-- A change of variables with the source digit fixed.
def stepEquiv (d : Bool) : Equiv.Perm (Word × Bool) where
  toFun := scatter d
  invFun := gather d
  left_inv := by intro x; revert d x; decide +kernel
  right_inv := by intro x; revert d x; decide +kernel

def Tape : ℕ → Type
  | 0 => Unit
  | n + 1 => Bool × Tape n

-- The result consists of the terminal pipeline and the whole exposed tape.
def tapeEquiv : (ds : List Bool) → Equiv.Perm (Word × Tape ds.length)
  | [] => Equiv.refl _
  | d :: ds =>
    let T := Tape ds.length
    let a := Equiv.prodAssoc Word Bool T
    let turn := a.symm.trans ((Equiv.prodCongr (stepEquiv d) (Equiv.refl T)).trans a)
    let side := a.symm.trans ((Equiv.prodCongr (Equiv.prodComm Word Bool)
      (Equiv.refl T)).trans (Equiv.prodAssoc Bool Word T))
    turn.trans (side.trans ((Equiv.prodCongr (Equiv.refl Bool) (tapeEquiv ds)).trans side.symm))

theorem tape_step (d : Bool) (ds : List Bool) (p : Word) (b : Bool) (bs : Tape ds.length) :
    tapeEquiv (d :: ds) (p, (b, bs)) =
      let u := tapeEquiv ds (advance d b p, bs)
      (u.1, (p.2.2.2, u.2)) := by rfl

theorem tape_bijective (ds : List Bool) : Function.Bijective (tapeEquiv ds) :=
  (tapeEquiv ds).bijective

def readBit (w : Word) := !(((w.1 ^^ w.2.1) ^^ w.2.2.1) ^^ w.2.2.2)

theorem recovery (p : Word) (d e f g a b c t : Bool) :
    (advance g t (advance f c (advance e b (advance d a p)))).2.2.2 ^^
       (!readBit (t, c, b, a)) = d := by
  simp only [advance, readBit]
  cases d <;> cases a <;> cases b <;> cases c <;> cases t <;> rfl

-- Here b is a retained control. Now d is an input and the outgoing
-- coordinate will be the exposed cell, in coordinates chosen by the reader.
def shift (b r : Bool) (v : Word × Bool) : Word × Bool :=
  (advance v.2 b v.1, v.1.2.2.2 ^^ (!r))

def unshift (b r : Bool) (v : Word × Bool) : Word × Bool :=
  ((v.1.2.1 ^^ b, v.1.2.2.1 ^^ b, v.1.2.2.2 ^^ b, v.2 ^^ (!r)), v.1.1 ^^ b)

theorem shift_inverse (b r : Bool) (v : Word × Bool) :
    unshift b r (shift b r v) = v ∧ shift b r (unshift b r v) = v := by
  revert b r v
  decide +kernel

structure Cell where
  n : ℕ
  x : Bool
  h : Bool

def swap (cap : ℕ) (s : Cell) : Cell :=
  let E := s.n + s.h.toNat
  if s.n ≤ cap ∧ s.x.toNat ≤ E ∧ E ≤ cap + s.x.toNat then
    ⟨E - s.x.toNat, s.h, s.x⟩
  else s

theorem reversible (cap : ℕ) (s : Cell) : swap cap (swap cap s) = s := by
  obtain ⟨n, x, h⟩ := s
  simp only [swap]
  split_ifs <;> simp only [Cell.mk.injEq, and_true] at * <;> omega

theorem conserve (cap : ℕ) (s : Cell) :
    (swap cap s).n + (swap cap s).h.toNat = s.n + s.h.toNat := by
  simp only [swap]
  split
  · simp only
    omega
  · rfl

theorem one_step (cap : ℕ) (s : Cell) (room : s.n < cap) :
    (swap cap s).n ≤ s.n + 1 ∧
    s.n + s.h.toNat ≤ (swap cap s).n + s.x.toNat := by
  have h : s.h.toNat ≤ 1 := by cases s.h <;> decide
  simp only [swap]
  split
  · simp only
    omega
  · omega

-- Independent inversion error with probability 1-q on a compulsory service.
theorem threshold (q : ℚ) :
    0 < 2/5 - (q * (1/4) + (1-q) * (3/4)) ↔ 7/10 < q := by
  constructor <;> intro h <;> linarith

theorem margin :
    let m : ℚ := (7/15) * (13/88) * (2/5 - 1/4)
    let N : ℚ := 99720000000
    m = 91/8800 ∧ 31000000 < N * m - 1000000000 - 8 ∧
      4000 < (31000000:ℚ)^2 / (2*N) := by
  norm_num

theorem advice_block :
    ((2:ℚ)^58 * (2/3:ℚ)^100)^5 < 1/5 ∧ 3 * (4/5:ℚ)^5 < 1 := by
  norm_num

end DeepThought.HistoryLift
