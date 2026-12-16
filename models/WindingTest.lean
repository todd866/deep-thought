import TwistRecord
import CommitTape

/-! Binary records of a reversible circle update. Fix the same tape in both
systems. The observer may initialise any phase, set the transverse coordinate
to any grid point, and choose any integral return interval. -/
namespace DeepThought.WindingTest
open Real TwistRecord CommitTape
noncomputable section

/-- Testing the sign after every possible initialisation identifies a rotation.
Both boundary points of the closed semicircle are assigned true. -/
theorem rotations {a b : Circle} (h : ∀ z, bit (a*z) = bit (b*z)) : a = b := by
  let c := b*a⁻¹
  have pos (z : Circle) (hz : 0 ≤ (z : ℂ).re) : 0 ≤ ((c*z : Circle) : ℂ).re := by
    have e := h (a⁻¹*z)
    rw [mul_inv_cancel_left, ← mul_assoc] at e
    have hb : bit (c*z) = true := e.symm.trans (decide_eq_true hz)
    exact of_decide_eq_true hb
  let i := Circle.exp (π/2)
  have hi : (i : ℂ) = Complex.I := by
    simp only [i, Circle.coe_exp, Complex.ofReal_div, Complex.ofReal_ofNat,
      Complex.exp_pi_div_two_mul_I]
  have plus := pos i (by simp [hi])
  have minus := pos (-i) (by simp [hi])
  simp only [Circle.coe_mul, Circle.coe_neg, hi, Complex.mul_re, Complex.neg_re,
    Complex.neg_im, Complex.I_re, Complex.I_im] at plus minus
  have iz : (c : ℂ).im = 0 := by linarith
  have rp : 0 ≤ (c : ℂ).re := by simpa using pos 1 (by simp)
  have sq := Complex.sq_norm (c : ℂ)
  rw [Circle.norm_coe, Complex.normSq_apply, iz] at sq
  have hc : c = 1 := by
    apply Circle.ext
    apply Complex.ext
    · rw [Circle.coe_one, Complex.one_re]
      nlinarith
    · simpa using iz
  exact (mul_inv_eq_one.mp hc).symm

def experiment (q n : ℤ) (tape : Tape) (a interval : ℤ) (z : Circle) : Record :=
  future (flow n ((a : ℝ)/q) interval) bit (tape,z)

/-- Even a fixed, known tape suffices. No refitting of the starting state is
allowed. The strongest binary observations identify exactly one residue class. -/
theorem binary_iff {q : ℤ} (hq : 0 < q) (n m : ℤ) (tape : Tape) :
    experiment q n tape = experiment q m tape ↔ q ∣ n-m := by
  rw [← grid_iff hq]
  constructor
  · intro eq a interval
    have step_eq : ∀ z, bit (flow n ((a : ℝ)/q) interval z) =
        bit (flow m ((a : ℝ)/q) interval z) := by
      intro z
      have e := congrFun (congrFun (congrFun eq a) interval) z
      exact (same_tape_iff _ _ _ _ _ _).mp e 1
    simp only [flow_formula] at step_eq
    apply Equiv.ext
    intro z
    rw [flow_formula, flow_formula, rotations step_eq]
  · intro same
    funext a t z
    exact same_initial _ _ _ _ _ (same a t)

/-- At any finite grid resolution, there is a distinct winding above any
specified bound with the very same records for all tapes. The first bit also
shows the phase genuinely contributes to each experiment. -/
theorem hidden_winding {q : ℤ} (hq : 0 < q) (n bound : ℤ) :
    ∃ m, bound < m ∧ ¬ Relabel n m ∧
      (∀ tape, experiment q n tape = experiment q m tape) ∧
      (∀ tape a t, experiment q n tape a t 1 0 ≠ experiment q n tape a t (Circle.exp π) 0) := by
  obtain ⟨m, gt, same, diff⟩ := unbounded hq n bound
  refine ⟨m, gt, diff, fun tape => (binary_iff hq n m tape).mpr ((grid_iff hq n m).mp same), ?_⟩
  intro tape a t
  apply first_bit_changes
  rw [opposite.1, opposite.2]
  decide

/-- The only winding indistinguishable at every grid resolution is itself.
For distinct n,m use one grid with more divisions than their difference. -/
theorem all_grids (n m : ℤ) (tape : Tape) :
    (∀ q : ℤ, 0 < q → experiment q n tape = experiment q m tape) ↔ n = m := by
  constructor
  · intro agree
    by_contra ne
    let q := |n-m|+1
    have pos : 0 < q := by unfold q; positivity
    have dvd := (binary_iff pos n m tape).mp (agree q pos)
    have hd : q ∣ |n-m| := by
      rcases le_total 0 (n-m) with h | h
      · rwa [abs_of_nonneg h]
      · rwa [abs_of_nonpos h, dvd_neg]
    have le := Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr ne)) hd
    unfold q at le
    omega
  · rintro rfl _ _
    rfl

/-- Example with a composite grid. The winding-zero and winding-1000
models agree at all tenths. At 1/2000 one step sends 1 to opposite bits. -/
theorem thousand (tape : Tape) :
    experiment 10 0 tape = experiment 10 1000 tape ∧
      bit (flow 0 (1/2000) 1 1) ≠ bit (flow 1000 (1/2000) 1 1) := by
  refine ⟨(binary_iff (by decide) _ _ _).mpr (by decide), ?_⟩
  have turn : 2 * π * ((1000 : ℤ) : ℝ) * 1 * (1/2000) = π := by norm_num; ring
  rw [flow_formula, flow_formula, turn, mul_one, mul_one]
  simp [opposite.1, opposite.2]

section Matrix
open TorusTwist
variable {I J : Type} [Fintype I] [Fintype J]

def survey (q : ℤ) (A : I → J → ℤ) (tape : Tape) (p : I → ℤ) (u : J → ℤ)
    (z : Circle) : Record :=
  future (Equiv.mulLeft (mixed A p (fun j => (u j : ℝ)/q))) bit (tape,z)

/-- The full matrix is observed modulo q entry by entry, even with binary
commits. Any independent integer multiples of q can be hidden at once. -/
theorem matrix_iff {q : ℤ} (hq : 0 < q) (A B : I → J → ℤ) (tape : Tape) :
    survey q A tape = survey q B tape ↔ ∀ i j, q ∣ A i j - B i j := by
  classical
  constructor
  · intro eq i j
    let p : I → ℤ := axis i 1
    let u : J → ℤ := axis j 1
    have probe : (fun l => (u l : ℝ)/q) = axis j (1/(q : ℝ)) := by
      funext l
      by_cases hl : l = j <;> simp [u, axis, hl]
    have h : ∀ z, bit (mixed A p (fun l => (u l : ℝ)/q) * z) =
        bit (mixed B p (fun l => (u l : ℝ)/q) * z) := by
      intro z
      have e := congrFun (congrFun (congrFun eq p) u) z
      exact (same_tape_iff _ _ _ _ _ _).mp e 1
    have he := rotations h
    unfold p at he
    rw [probe, sample, sample, seam, seam, Circle.exp_eq_exp] at he
    obtain ⟨k, hk⟩ := he
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    refine ⟨k, Int.cast_injective (α := ℝ) ?_⟩
    push_cast at hk ⊢
    field_simp at hk
    linarith
  · intro h
    funext p u z
    have same : mixed A p (fun l => (u l : ℝ)/q) = mixed B p (fun l => (u l : ℝ)/q) := by
      unfold mixed
      apply Finset.prod_congr rfl
      intro i _
      apply Finset.prod_congr rfl
      intro j _
      have eq := (grid_iff hq _ _).mpr (h i j) (u j) (p i)
      have v := congrArg (fun e : Equiv.Perm Circle => e 1) eq
      simpa only [integer_return, mul_one] using v
    simp only [survey, same]

end Matrix
end
end DeepThought.WindingTest
