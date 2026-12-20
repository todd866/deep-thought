import Mathlib
namespace DeepThought.PulseProgram
variable {S A P H : Type}

/-- A pulse word acts on the internal state in chronological order. -/
def act (step : A → S → S) (w : List A) (s : S) := w.foldl (fun x a => step a x) s

theorem compose (step : A → S → S) (u v : List A) :
    act step (u ++ v) = act step v ∘ act step u := by
  funext s
  simp [act]

theorem preserve (step : A → S → S) (rev : ∀ a, Function.Injective (step a))
    (w : List A) : Function.Injective (act step w) := by
  induction w with
  | nil => exact Function.injective_id
  | cons a w ih => exact ih.comp (rev a)

/-- The readout can itself be a complete response function on future probes.
Each requested response must accommodate every allowed prior history. -/
theorem capacity [Fintype P] [Fintype H] [Fintype S]
    (step : A → S → S) (rev : ∀ a, Function.Injective (step a))
    (start : H → S) (distinct : Function.Injective start)
    (readout : S → P) (code : P → List A)
    (writes : ∀ p h, readout (act step (code p) (start h)) = p) :
    Fintype.card P * Fintype.card H ≤ Fintype.card S := by
  rw [← Fintype.card_prod]
  apply Fintype.card_le_of_injective (fun x : P × H => act step (code x.1) (start x.2))
  rintro ⟨p,h⟩ ⟨q,k⟩ e
  change act step (code p) (start h) = act step (code q) (start k) at e
  have eq := congrArg readout e
  rw [writes,writes] at eq
  subst q
  exact Prod.ext rfl (distinct (preserve step rev _ e))

/-- Sharp for arbitrary program alphabets. Each pulse swaps the blank label
with its own label, retaining the history in the second register. -/
theorem attain [DecidableEq P] (blank : P) (H : Type) :
    ∃ step : P → P × H → P × H, (∀ a, Function.Injective (step a)) ∧
      ∀ p h, act step [p] (blank,h) = (p,h) := by
  refine ⟨fun a x => (Equiv.swap blank a x.1,x.2),?_,?_⟩
  · intro a x y e
    have f := congrArg Prod.fst e
    have g := congrArg Prod.snd e
    exact Prod.ext ((Equiv.swap blank a).injective f) g
  · intro p h
    simp [act]

end DeepThought.PulseProgram
