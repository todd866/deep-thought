import Mathlib
namespace DeepThought.ResetRun
noncomputable section
open Finset
variable {m r : ℕ}

-- A contrast with zero sum has constant expected value in all candidate states.
theorem contrast (hr : 0 < r) (small : r < m) (x : Fin m → Fin r → ℝ) :
    ∃ v : Fin m → ℝ, v ≠ 0 ∧ ∑ j, v j = 0 ∧
      ∃ C : ℝ, ∀ s, ∑ j, v j * x j s = C := by
  let o : Fin r := ⟨0, hr⟩
  let y : Fin m → Fin r → ℝ := fun j s =>
    if s = o then 1 else x j s - x j o
  have dep : ¬ LinearIndependent ℝ y := by
    intro h
    have b : m ≤ r := by simpa using h.fintype_card_le_finrank
    omega
  rw [Fintype.linearIndependent_iff] at dep
  push Not at dep
  obtain ⟨v,hv,j,hj⟩ := dep
  have row (s : Fin r) : ∑ i, v i * y i s = 0 := by
    simpa [sum_apply] using congrFun hv s
  refine ⟨v, fun h => hj (by simp [h]), by simpa [y] using row o,
    ∑ i, v i * x i o, ?_⟩
  intro s
  by_cases e : s = o
  · rw [e]
  · exact sub_eq_zero.mp (by simpa [y,e,mul_sub,sum_sub_distrib] using row s)

theorem peak (v : Fin m → ℝ) (hne : v ≠ 0) :
    ∃ i, 0 < |v i| ∧ ∑ j, |v j| ≤ (m:ℝ) * |v i| := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun k => |v k|) ⟨j,mem_univ j⟩
  refine ⟨i,lt_of_lt_of_le (abs_pos.mpr hj) (hi j (mem_univ j)), ?_⟩
  simpa using sum_le_sum hi

-- The attenuated all-ones term disappears, leaving exactly the matching lag.
theorem matched (v : Fin m → ℝ) (hz : ∑ j, v j = 0)
    (L : ℝ) (i : Fin m) :
    (∑ j, v j * (L * ((if i = j then (m:ℝ) else 0) - 1))) = L * m * v i := by
  simp [mul_sub, sum_sub_distrib, ← sum_mul, hz]
  ring

theorem noiseMargin (d residual score : ℝ)
    (mixing : residual ≤ d / 4) (bound : d - 2 * residual ≤ score) :
    1/2 + d/4 ≤ (1+score)/2 := by linarith

end
end DeepThought.ResetRun
