import TwistRecord

/-! A block of length p+1 has a single signed closing edge. The rate is
the real lift of an integer map on a torus. Time is measured in turns. -/
namespace DeepThought.CycleBlock
open Real
noncomputable section

def rate (p : ℕ) (b : Bool) (y : Fin (p+1) → ℝ) : Fin (p+1) → ℝ :=
  Fin.lastCases (2 * y (Fin.last p) - (if b then y 0 else -y 0))
    (fun i => 2 * y i.castSucc - y i.succ)

def seam (p : ℕ) (b : Bool) (z : Fin (p+1) → Circle) : Fin (p+1) → Circle :=
  Fin.lastCases (z (Fin.last p)^2 / (if b then z 0 else (z 0)⁻¹))
    (fun i => z i.castSucc ^ 2 / z i.succ)

theorem last_rate (p : ℕ) (b : Bool) (y : Fin (p+1) → ℝ) :
    rate p b y (Fin.last p) = 2 * y (Fin.last p) - (if b then y 0 else -y 0) := by
  simp [rate]

theorem other_rate (p : ℕ) (b : Bool) (y : Fin (p+1) → ℝ) (i : Fin p) :
    rate p b y i.castSucc = 2 * y i.castSucc - y i.succ := by
  simp [rate]

/-- Passing from lifted coordinates to phases commutes with one return. -/
theorem lift (p : ℕ) (b : Bool) (y : Fin (p+1) → ℝ) (i : Fin (p+1)) :
    seam p b (fun j => Circle.exp (2 * π * y j)) i =
      Circle.exp (2 * π * rate p b y i) := by
  have twice (x : ℝ) : Circle.exp (2 * π * x) ^ 2 = Circle.exp (2 * π * (2*x)) := by
    rw [sq, ← Circle.exp_add]
    congr 1
    ring
  induction i using Fin.lastCases with
  | last =>
    rw [last_rate]
    cases b <;> simp only [seam, Fin.lastCases_last, twice, Bool.false_eq_true, ↓reduceIte,
      ← Circle.exp_neg, ← Circle.exp_sub] <;> congr 1 <;> ring
  | cast i =>
    rw [other_rate]
    simp only [seam, Fin.lastCases_castSucc, twice, ← Circle.exp_sub]
    congr 1
    ring

theorem continuous_seam (p : ℕ) (b : Bool) : Continuous (seam p b) := by
  apply continuous_pi
  intro i
  induction i using Fin.lastCases with
  | last => cases b <;> simp [seam] <;> fun_prop
  | cast i => simp [seam]; fun_prop

theorem seam_mul (p : ℕ) (b : Bool) (v w : Fin (p+1) → Circle) :
    seam p b (v*w) = seam p b v * seam p b w := by
  funext i
  induction i using Fin.lastCases with
  | last => cases b <;> simp [seam, mul_pow, div_eq_mul_inv] <;> ac_rfl
  | cast i => simp [seam, mul_pow, div_eq_mul_inv]; ac_rfl

/-- The chain is forced by its first point. Closing the chain tests a
power against either its input or its inverse. -/
theorem kernel {p : ℕ} (b : Bool) (z : Fin (p+1) → Circle) :
    seam p b z = 1 ↔
      (∀ i, z i = z 0 ^ (2 ^ i.val : ℕ)) ∧
      z 0 ^ (2 ^ (p+1) : ℕ) = (if b then z 0 else (z 0)⁻¹) := by
  constructor
  · intro h
    have chain (i : Fin (p+1)) : z i = z 0 ^ (2 ^ i.val : ℕ) := by
      induction i using Fin.induction with
      | zero => simp
      | succ i ih =>
        have s := congrFun h i.castSucc
        simp only [seam, Fin.lastCases_castSucc, Pi.one_apply, div_eq_one] at s
        rw [← s, ih, Fin.val_succ, Fin.val_castSucc, pow_succ (2 : ℕ) i.val, pow_mul]
    refine ⟨chain, ?_⟩
    have last := congrFun h (Fin.last p)
    simp only [seam, Fin.lastCases_last, Pi.one_apply, div_eq_one] at last
    rw [chain (Fin.last p), Fin.val_last, ← pow_mul, ← pow_succ] at last
    exact last
  · rintro ⟨chain, last⟩
    funext i
    induction i using Fin.lastCases with
    | last =>
      simp only [seam, Fin.lastCases_last, Pi.one_apply, div_eq_one]
      rw [chain (Fin.last p), Fin.val_last, ← pow_mul, ← pow_succ, last]
    | cast i =>
      simp only [seam, Fin.lastCases_castSucc, Pi.one_apply, div_eq_one]
      rw [chain i.castSucc, chain i.succ, Fin.val_succ, Fin.val_castSucc, pow_succ (2 : ℕ) i.val, pow_mul]

end
end DeepThought.CycleBlock
