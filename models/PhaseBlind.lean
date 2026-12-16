import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Basic

/-! A finite test can be made topologically blind by multiplying its
coordinate defects.  One exact hit at any tested coordinate gives the
same output as the all-ones state, while the all-minus state gives the
opposite point on the circle. -/
namespace DeepThought.PhaseBlind
open Real
noncomputable section

abbrev Torus := ℕ → Circle

def coordinate (i : ℕ) (x : Torus) : ℝ := (x i : ℂ).re

def phase (S : Finset ℕ) (x : Torus) : ℝ :=
  π * ∏ i ∈ S, (1 - coordinate i x) / 2

def readout (S : Finset ℕ) : C(Torus, Circle) :=
  ⟨fun x => Circle.exp (phase S x), by
    unfold phase coordinate
    have c (i : ℕ) : Continuous (fun x : Torus =>
        (1 - ((x i : ℂ).re)) / 2) := by
      fun_prop
    have hp : Continuous (fun x : Torus => ∏ i ∈ S,
        (1 - ((x i : ℂ).re)) / 2) := by
      induction S using Finset.induction_on with
      | empty => exact continuous_const
      | @insert a S ha ih =>
          simp only [Finset.prod_insert ha]
          exact (c a).mul ih
    exact Circle.exp.continuous.comp (continuous_const.mul hp)⟩

theorem readout_eq_one_of_mem {S : Finset ℕ} {x : Torus} {i : ℕ}
    (hi : i ∈ S) (hx : x i = 1) : readout S x = 1 := by
  unfold readout phase coordinate
  have hz : (1 - ((x i : ℂ).re)) / 2 = 0 := by
    have hc0 := congrArg (fun z : Circle => (z : ℂ).re) hx
    have hc : ((x i : ℂ).re) = 1 := by
      convert hc0 using 1
      norm_num
    rw [hc]
    norm_num
  change Circle.exp (π * ∏ j ∈ S, (1 - ((x j : ℂ).re)) / 2) = 1
  have hp : (∏ j ∈ S, (1 - ((x j : ℂ).re)) / 2) = 0 := by
    apply Finset.prod_eq_zero hi
    exact hz
  rw [hp]
  simp

theorem readout_all_minus {S : Finset ℕ} :
    readout S (fun _ => (-1 : Circle)) = -1 := by
  unfold readout phase coordinate
  change Circle.exp (π * ∏ i ∈ S, (1 - (((-1 : Circle) : ℂ)).re) / 2) = -1
  have hprod : (∏ i ∈ S, (1 - (((-1 : Circle) : ℂ)).re) / 2) = 1 := by
    apply Finset.prod_eq_one
    intro i hi
    norm_num
  rw [hprod]
  apply Circle.ext
  simp only [Circle.coe_exp]
  simp

theorem homotopic_one (S : Finset ℕ) :
    (readout S).Homotopic (ContinuousMap.const _ 1) := by
  refine ⟨{ toFun := fun p => Circle.exp ((1 - p.1.val) * phase S p.2)
            continuous_toFun := ?_
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · unfold phase coordinate
    have c (i : ℕ) : Continuous (fun x : unitInterval × Torus =>
        (1 - ((x.2 i : ℂ).re)) / 2) := by
      fun_prop
    have hp : Continuous (fun x : unitInterval × Torus => ∏ i ∈ S,
        (1 - ((x.2 i : ℂ).re)) / 2) := by
      induction S using Finset.induction_on with
      | empty => exact continuous_const
      | @insert a S ha ih =>
          simp only [Finset.prod_insert ha]
          exact (c a).mul ih
    exact Circle.exp.continuous.comp (by fun_prop : Continuous
      (fun p : unitInterval × Torus =>
        (1 - p.1.val) * (π * ∏ i ∈ S,
          (1 - ((p.2 i : ℂ).re)) / 2)))
  · intro x
    simp [readout, phase]
  · intro x
    simp

theorem fewer_than_card {S T : Finset ℕ} (hcard : T.card < S.card)
    (x : Torus) (hx : ∀ i, i ∈ S → i ∉ T → x i = 1) :
    readout S x = 1 := by
  obtain ⟨i, hi⟩ := Finset.sdiff_nonempty_of_card_lt_card hcard
  have hmem := Finset.mem_sdiff.mp hi
  exact readout_eq_one_of_mem hmem.1 (hx i hmem.1 hmem.2)

end
end DeepThought.PhaseBlind
