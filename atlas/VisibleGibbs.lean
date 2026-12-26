import HiddenDirection
namespace DeepThought.VisibleGibbs
open ParityCurrent HiddenDirection Finset
noncomputable section
variable {k : Nat}

theorem cancel_term (P g : Word k → ℝ) (fair : fairDrops P) (i : Fin k)
    (miss : ∀ w, g (ParityCurrent.flip i w) = g w) :
    ∑ w, (P w - 1)*g w = 0 := by
  have e := Equiv.sum_comp (twice i).toPerm (fun w => (P w - 1)*g w)
  change (∑ w, (P (ParityCurrent.flip i w) - 1)*g (ParityCurrent.flip i w)) =
    ∑ w, (P w - 1)*g w at e
  have neg : (∑ w, (P (ParityCurrent.flip i w) - 1)*g (ParityCurrent.flip i w)) =
      -(∑ w, (P w - 1)*g w) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro w _
    rw [miss w,show P (ParityCurrent.flip i w) = 2-P w by linarith [fair i w]]
    ring
  linarith

-- The normalising constant can be included as another term for k > 0.
theorem uniform {I : Type} [Fintype I] (P : Word k → ℝ) (pos : ∀ w, 0 < P w)
    (fair : fairDrops P) (terms : I → Word k → ℝ)
    (miss : ∀ j, ∃ i, ∀ w, terms j (ParityCurrent.flip i w) = terms j w)
    (law : ∀ w, Real.log (P w) = ∑ j, terms j w) : ∀ w, P w = 1 := by
  have zero : ∑ w, (P w - 1)*Real.log (P w) = 0 := by
    simp only [law,mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro j _
    obtain ⟨i,h⟩ := miss j
    exact cancel_term P (terms j) fair i h
  have strict (w : Word k) (ne : P w ≠ 1) : 0 < (P w - 1)*Real.log (P w) := by
    rcases lt_or_gt_of_ne ne with a | a
    · exact mul_pos_of_neg_of_neg (by linarith) (Real.log_neg (pos w) a)
    · exact mul_pos (by linarith) (Real.log_pos a)
  intro w
  by_contra bad
  have p : 0 < ∑ v, (P v - 1)*Real.log (P v) := by
    apply sum_pos'
    · intro v _
      by_cases a : P v = 1
      · simp [a]
      · exact (strict v a).le
    · exact ⟨w,mem_univ _,strict w bad⟩
  linarith

end
end DeepThought.VisibleGibbs
