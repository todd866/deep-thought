import ScatterSlide

/-! After shifting one sequence, its initial slot is free. Move a
fraction t of the squared amplitude into that slot, distributing the
remaining fraction proportionally across the old coordinates. The
homotopy stays in one shell, including when the prescribed mass is zero. -/
namespace DeepThought.ScatterContract
open ScatterShell ScatterSlide
noncomputable section

def scale (t : unitInterval) (v : Scalar) : Scalar :=
  fun n => Real.sqrt (1 - t.val) * v n

def fill (q : ℝ) (t : unitInterval) (v : Scalar) : Scalar
  | 0 => Real.sqrt (t.val * q)
  | n+1 => scale t v n

theorem scale_sum (t : unitInterval) {v : Scalar} (hv : ScatterShell.Finite v) :
    HasSum (fun n => (scale t v n)^2) ((1 - t.val) * mass v) := by
  simp only [scale, mul_pow, Real.sq_sqrt (sub_nonneg.mpr t.property.2)]
  exact (Summable.hasSum hv).mul_left _

theorem fill_sum {q : ℝ} (hq : 0 ≤ q) (t : unitInterval) {v : Scalar}
    (hv : ScatterShell.Finite v) :
    HasSum (fun n => (fill q t v n)^2) (t.val*q + (1 - t.val) * mass v) := by
  apply (hasSum_nat_add_iff' 1).mp
  simp only [Finset.sum_range_one, fill, Real.sq_sqrt (mul_nonneg t.property.1 hq),
    add_sub_cancel_left]
  exact scale_sum t hv

theorem preserve {q : ℝ} (hq : 0 ≤ q) (t : unitInterval) (x : ↥(shell q)) :
    (fill q t x.val.1, scale t x.val.2) ∈ shell q := by
  have a := fill_sum hq t x.property.1
  have b := scale_sum t x.property.2.1
  refine ⟨a.summable, b.summable, ?_⟩
  change mass (fill q t x.val.1) + mass (scale t x.val.2) = q
  rw [mass, mass, a.tsum_eq, b.tsum_eq, add_assoc, ← mul_add, x.property.2.2]
  ring

/-- At the endpoint only the very first coordinate is occupied. -/
def pole {q : ℝ} (hq : 0 ≤ q) : ↥(shell q) :=
  ⟨(fill q 1 0, 0), (fill_sum hq 1 finite_zero).summable, finite_zero, by
    change mass (fill q 1 0) + mass 0 = q
    rw [mass_zero, mass, (fill_sum hq 1 finite_zero).tsum_eq]
    simp⟩

theorem to_pole {q : ℝ} (hq : 0 ≤ q) :
    (shifted q).Homotopic (ContinuousMap.const _ (pole hq)) := by
  refine ⟨{ toFun := fun p => ⟨_, preserve hq p.1 p.2⟩
            continuous_toFun := ?_
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · refine continuous_pi fun n => ?_
      cases n <;> simp only [fill, scale] <;> fun_prop
    · refine continuous_pi fun n => ?_
      simp only [scale]
      fun_prop
  · intro x
    apply Subtype.ext
    change (fill q 0 x.val.1, scale 0 x.val.2) = (shift x.val.1, x.val.2)
    apply Prod.ext <;> funext n <;> cases n <;> simp [fill, scale, shift]
  · intro x
    apply Subtype.ext
    change (fill q 1 x.val.1, scale 1 x.val.2) = (fill q 1 0, 0)
    apply Prod.ext <;> funext n <;> cases n <;> simp [fill, scale]

theorem contractible {q : ℝ} (hq : 0 ≤ q) : ContractibleSpace ↥(shell q) := by
  apply (contractible_iff_id_nullhomotopic _).mpr
  exact ⟨pole hq, (slide q).trans (to_pole hq)⟩

end
end DeepThought.ScatterContract
