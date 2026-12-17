import Std

/-! Fix one outcome path. Each block evolves by its own map for each
operation on this path. Off-diagonal blocks need never be zero. -/
namespace DeepThought.SquareMixed

inductive Sign where
  | plus | minus

abbrev Blocks (α : Type) := Sign → Sign → α
abbrev Step (α : Type) := Sign → Sign → α → α

def run {α : Type} (ρ : Blocks α) : List (Step α) → Blocks α
  | [] => ρ
  | f :: fs => run (fun i j => f i j (ρ i j)) fs

theorem diagonal {α : Type} (ρ σ : Blocks α) (h : ∀ i, ρ i i = σ i i)
    (path : List (Step α)) : ∀ i, run ρ path i i = run σ path i i := by
  induction path generalizing ρ σ with
  | nil => exact h
  | cons f fs ih =>
    simp only [run]
    apply ih
    intro i
    rw [h i]

def discard {α : Type} [Add α] (ρ : Blocks α) : α :=
  ρ .plus .plus + ρ .minus .minus

theorem transcript {α β : Type} [Add α] (ρ σ : Blocks α)
    (h : ∀ i, ρ i i = σ i i) (path : List (Step α)) (readout : α → β) :
    readout (discard (run ρ path)) = readout (discard (run σ path)) := by
  unfold discard
  rw [diagonal ρ σ h path .plus, diagonal ρ σ h path .minus]

end DeepThought.SquareMixed
