import SquareLocal

/-! Minimum conditional loss given a clue about the row only.
Weights are unnormalized. Divide by three for a uniform column. -/
namespace DeepThought.SquareAdvice
open SquareLocal Finset

noncomputable def cost (p : Plan) (w : Index → ℝ) : ℝ :=
  ∑ c : Cell, if p.alice c.1 c.2 = p.bob c.2 c.1 then 0 else w c.1

theorem lower (p : Plan) (w : Index → ℝ) (hw : ∀ i, 0 ≤ w i)
    (m : Index) (hm : ∀ i, w m ≤ w i) : w m ≤ cost p w := by
  have h := obstruction p
  push Not at h
  obtain ⟨i,j,hij⟩ := h
  unfold cost
  let f : Cell → ℝ := fun c => if p.alice c.1 c.2 = p.bob c.2 c.1 then 0 else w c.1
  have hf : ∀ c ∈ (univ : Finset Cell), 0 ≤ f c := by
    intro c _
    unfold f
    split
    · exact le_rfl
    · exact hw _
  have b : f (i,j) ≤ ∑ c : Cell, f c := single_le_sum hf (mem_univ (i,j))
  have e : f (i,j) = w i := by simp [f,hij]
  exact (hm i).trans (e ▸ b : w i ≤ ∑ c : Cell, f c)

def move (m : Index) : Plan where
  alice := optimum.alice
  bob j i := if i = (if j = 2 then m else 0) then 1 else 0
  rows := optimum.rows
  cols := by revert m; decide

theorem uniqueLoss : ∀ m i j : Index,
    (move m).alice i j ≠ (move m).bob j i ↔ (i,j) = (m,2) := by decide

theorem attainedCost (m : Index) (w : Index → ℝ) : cost (move m) w = w m := by
  unfold cost
  have eq : ∀ c : Cell, (if (move m).alice c.1 c.2 = (move m).bob c.2 c.1
      then (0 : ℝ) else w c.1) = if c = (m,2) then w m else 0 := by
    rintro ⟨i,j⟩
    by_cases h : (i,j) = (m,2)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      simp [ite_eq_right ((uniqueLoss i i 2).mpr rfl)]
    · have a := not_ne_iff.mp (mt (uniqueLoss m i j).mp h)
      simp only [a, ite_true, ite_eq_right h]
  simp_rw [eq]
  simp

end DeepThought.SquareAdvice
