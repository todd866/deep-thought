import ReaderForward

/-! Moving back to the failed site is unnecessary. On every possible
transcript the run visits the site list in order, with no skips or returns. -/
namespace DeepThought.ReaderPath
open ReaderTree ReaderForward ReaderRetry ReaderClock ReaderLink
variable {n t : ℕ}

/-- Each branch either stays at the current site or advances exactly one
place in the list. A leaf must have exhausted the list. -/
def Visits : {t : ℕ} → Tree n t → List (Fin n) → Prop
  | _, .leaf _, l => l = []
  | _, .branch _ _, [] => False
  | _, .branch q next, i :: l =>
      q.site = i ∧ ∀ b, Visits (next b) (i::l) ∨ Visits (next b) l

theorem later (est : Config n) (l : List (Fin n)) : Visits (after est l) l := by
  induction l generalizing est with
  | nil => rfl
  | cons i tail ih =>
    rw [after]
    refine ⟨rfl,fun _ => Or.inl ⟨rfl,fun a => Or.inl ⟨rfl,fun b => Or.inr ?_⟩⟩⟩
    exact ih _

theorem order (last : Fin n) (est : Config n) (l : List (Fin n)) :
    Visits (walk last est l) (if l = [] then [last] else l) := by
  induction l generalizing est last with
  | nil =>
    rw [walk,ite_eq_left rfl]
    exact ⟨rfl,fun _ => Or.inl ⟨rfl, fun _ => Or.inr rfl⟩⟩
  | cons i tail ih =>
    rw [walk,ite_eq_right (List.cons_ne_nil _ _)]
    refine ⟨rfl,fun a => Or.inl ⟨rfl,fun b => Or.inl ⟨rfl,fun c => ?_⟩⟩⟩
    dsimp only
    split
    · have h := ih i (Function.update est i (a,b))
      by_cases empty : tail = []
      · subst tail
        exact Or.inl h
      · rw [ite_eq_right empty] at h
        exact Or.inr h
    · exact Or.inl ⟨rfl,fun _ => Or.inl ⟨rfl,fun _ => Or.inr (later _ _)⟩⟩

theorem sharp (d : Equiv.Perm (Fin n)) (m : ℕ) (close : d^(2^m) = 1) (i : Fin n) :
    (∃ tree : Tree n (3*n+2), Visits tree (List.finRange n) ∧ Works d m 0 tree (fun _ => 0)) ∧
    ∀ (k : ℕ) (tree : Tree n k), Works d m 0 tree (fun _ => 0) → 3*n+2 ≤ k := by
  refine ⟨?_,fun _ tree => lower d m close i tree⟩
  let blank : Config n := fun _ => (false,false)
  let tree := walk i blank (List.finRange n)
  have ok : Works d m 0 tree (fun _ => 0) := by
    apply (interpret d m close 0 tree (fun _ => 0)).mpr
    rw [show timed 0 tree = tree from clock _ _ _ _ rfl]
    apply corrected
    intro y _ j hj
    exact False.elim (hj (List.mem_finRange j))
  have h := order i blank (List.finRange n)
  have ne : List.finRange n ≠ [] := fun eq => by
    have mem := List.mem_finRange i
    rw [eq] at mem
    contradiction
  rw [ite_eq_right ne] at h
  have e : ∃ a : Tree n (3*(List.finRange n).length+2),
      Visits a (List.finRange n) ∧ Works d m 0 a (fun _ => 0) := ⟨tree,h,ok⟩
  rw [List.length_finRange] at e
  exact e

end DeepThought.ReaderPath
