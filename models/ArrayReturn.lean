import ArrayDyadic
import ArrayFibre
import Mathlib.Analysis.SpecificLimits.Basic

/-! Infinitely many different global states can return to the starting
state on every fixed finite window, with a silent observer at all times. -/
namespace DeepThought.ArrayReturn
open ArrayIntegral ArrayLine ArrayDyadic Filter Topology
noncomputable section

theorem local_return {x : Space} (zero : Silent (history x)) (m : ℕ) (j t : ℤ)
    (reach : 0 ≤ j + 2^m) : run x (t + 2^m) j = run x t j := by
  rw [← recover, ← recover x t]
  unfold slice
  rw [show t + (2:ℤ)^m - 1 = (t-1) + 2^m by omega,
    repeats (valid x) zero m j (t-1) reach, repeats (valid x) zero m j t reach]

theorem returns {x : Space} (zero : Silent (history x)) :
    Tendsto (fun m : ℕ => run x (2^m)) atTop (𝓝 x) := by
  apply tendsto_pi_nhds.mpr
  intro j
  have h := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℤ) < 2 by decide)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h.eventually (eventually_ge_atTop (-j))] with m hm
  have e := local_return zero m j 0 (by change -j ≤ (2:ℤ)^m at hm; omega)
  rw [zero_add,now] at e
  exact e.symm

theorem invisible :
    ∃ x : Space, Silent (history x) ∧
      Function.Injective (fun m : ℕ => run x (2^m)) ∧
      Tendsto (fun m : ℕ => run x (2^m)) atTop (𝓝 x) := by
  let p : Stream × Bits := (fun _ => false,fun _ => true)
  let x := ArrayLine.split.symm p
  have e : (history x 0,hidden (history x)) = p := ArrayLine.split.apply_symm_apply p
  have z : Silent (history x) := fun t => congrFun (congrArg Prod.fst e) t
  have start := congrFun (congrArg Prod.snd e) 0
  exact ⟨x,z,distinct z start,returns z⟩

/-- Both values at the first site can be chosen independently.
The third observation is then forced, at every dyadic separation. -/
theorem triple (m : ℕ) (a b c : Bool) :
    (∃ x : Space, history x 0 0 = a ∧ history x 0 (2^m) = b ∧
      history x (2^m) (2 * 2^m) = c) ↔ c = (a ^^ b) := by
  have rule (x : Space) : history x (2^m) (2 * 2^m) =
      (history x 0 0 ^^ history x 0 (2^m)) := by
    simpa only [zero_add] using scale (valid x) m 0 0
  constructor
  · rintro ⟨x,e,f,g⟩
    rw [← g,rule,e,f]
  · intro e
    let p : Stream × Bits := (fun t => if t = 0 then a else b,fun _ => false)
    let x := ArrayLine.split.symm p
    have f : history x 0 = p.1 := congrArg Prod.fst (ArrayLine.split.apply_symm_apply p)
    refine ⟨x,?_,?_,?_⟩
    · rw [f]; simp [p]
    · rw [f]; simp [p]
    · rw [rule,f,e]; simp [p]

end
end DeepThought.ArrayReturn
