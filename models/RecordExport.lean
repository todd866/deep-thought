import RecordWindow
import Mathlib.Topology.Instances.Real.Lemmas

/-! The information that must survive elsewhere if an overwrite is
part of a reversible change. Only continuity on a fixed-answer cube
is required. -/
namespace DeepThought.RecordExport
open RecordWindow RecordCut Function Topology
noncomputable section

def sweep : Plan := fun log => ⟨log.length,0⟩

abbrev Cube (n : ℕ) := Fin n → Set.Icc (0 : ℝ) 1

def prepare (n : ℕ) (a : Cube n) : Carriers :=
  fun i => if h : i < n then 1 + (a ⟨i,h⟩ : ℝ) else 0

theorem recover_input (n : ℕ) : Injective (prepare n) := by
  intro a b e
  funext i
  apply Subtype.ext
  simpa [prepare,i.isLt] using congrFun e i.val

theorem positive (n : ℕ) (a : Cube n) (i : ℕ) : 0 ≤ prepare n a i := by
  unfold prepare
  split
  · rename_i hi
    exact add_nonneg zero_le_one (a ⟨i,hi⟩).property.1
  · exact le_rfl

theorem sweep_nonneg (x : Carriers) (h : ∀ i, 0 ≤ x i) (n : ℕ) :
    play .erase sweep x n =
      (List.replicate n true,fun i => if i < n then 1 else x i) := by
  induction n with
  | zero => simp [play]
  | succ n ih =>
    let z : Carriers := fun i => if i < n then 1 else x i
    have bit : answer ⟨n,0⟩ z = true := (yes _ _).mpr (by simpa [z] using h n)
    unfold z at bit
    rw [play,ih]
    simp only [sweep,List.length_replicate,after,bit,canonical,
      ite_true,zero_add,List.replicate_succ,Prod.mk.injEq,true_and]
    funext i
    by_cases e : i = n
    · simp [e]
    · rw [update_of_ne e]
      simp only [show i < n+1 ↔ i < n by omega]

theorem same (n : ℕ) (a : Cube n) :
    play .erase sweep (prepare n a) n =
      (List.replicate n true,fun i => if i < n then (1 : ℝ) else 0) := by
  rw [sweep_nonneg _ (positive n a)]
  congr 1
  funext i
  by_cases h : i < n <;> simp [prepare,h]

theorem saved {E : Type*} (n : ℕ) (save : Carriers → E)
    (rev : Injective (fun x => (play .erase sweep x n,save x))) :
    Injective (save ∘ prepare n) := by
  intro a b h
  apply recover_input n
  apply rev
  exact Prod.ext ((same n a).trans (same n b).symm) h

theorem hidden_cube {E : Type*} [TopologicalSpace E] [T2Space E]
    (n : ℕ) (save : Carriers → E)
    (rev : Injective (fun x => (play .erase sweep x n,save x)))
    (regular : Continuous (save ∘ prepare n)) :
    IsClosedEmbedding (save ∘ prepare n) :=
  regular.isClosedEmbedding (saved n save rev)

theorem remaining (x : Carriers) (n i : ℕ) (late : n ≤ i) :
    (play .erase sweep x n).2 i = x i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [play]
    simp only [sweep,RecordWindow.length]
    rw [untouched _ _ _ _ (show i ≠ n by omega)]
    exact ih (by omega)

/-- Saving exactly the original values of the touched carriers suffices. -/
theorem enough (n : ℕ) : Injective
    (fun x : Carriers => (play .erase sweep x n,fun i : Fin n => x i)) := by
  intro x y h
  funext i
  by_cases lt : i < n
  · exact congrFun (congrArg Prod.snd h) ⟨i,lt⟩
  · rw [← remaining x n i (le_of_not_gt lt),← remaining y n i (le_of_not_gt lt)]
    exact congrFun (congrArg (fun t => t.1.2) h) i

end
end DeepThought.RecordExport
