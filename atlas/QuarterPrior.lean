import Mathlib

namespace DeepThought.QuarterPrior
variable {m k : ℕ} {Time Value : Type}

def hits (g : Fin m → Bool → Bool) : ℕ :=
  ∑ j, ((if g j false = false then 1 else 0 : ℕ) +
        (if g j true = true then 1 else 0))

variable (obs : Fin m → Bool → Time → Value)

/-- Each time can distinguish at most one pair of histories. -/
theorem fixed (slot : Time → Fin m)
    (outside : ∀ j t, slot t ≠ j → obs j false t = obs j true t)
    (t : Fin k → Time) (decode : (Fin k → Value) → Bool) :
    hits (fun j b => decode (fun i => obs j b (t i))) ≤ m + k := by
  let S := Finset.univ.image (fun i => slot (t i))
  have hc : S.card ≤ k := Finset.card_image_le.trans (by simp)
  unfold hits
  calc
    _ ≤ ∑ j : Fin m, (1 + if j ∈ S then 1 else 0 : ℕ) := by
      apply Finset.sum_le_sum
      intro j _
      by_cases h : j ∈ S
      · simp only [h, ↓reduceIte]
        split_ifs <;> decide
      · have eq : (fun i => obs j false (t i)) = (fun i => obs j true (t i)) :=
          funext fun i => outside j _ (fun e => h (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, e⟩))
        simp only [eq, h, ↓reduceIte]
        split_ifs <;> grind
    _ = m + S.card := by simp [Finset.sum_add_distrib]
    _ ≤ _ := Nat.add_le_add_left hc m

theorem adaptive (cue : Time) (probe : Fin m → Time) (which : Value → Fin m)
    (bit : Value → Bool) (tag : ∀ j b, which (obs j b cue) = j)
    (read : ∀ j b, bit (obs j b (probe j)) = b) :
    hits (fun j b => bit (obs j b (probe (which (obs j b cue))))) = 2*m := by
  simp [hits, tag, read, Nat.mul_comm]

theorem attain (probe : Fin m → Time) (bit : Value → Bool)
    (signal : ∀ j b i, bit (obs j b (probe i)) = true ↔ b = true ∧ i = j)
    (s : Fin k ↪ Fin m) :
    hits (fun j b => decide (∃ i, bit (obs j b (probe (s i))) = true)) = m+k := by
  let S := Finset.univ.image s
  have hc : S.card = k := by simp [S, Finset.card_image_of_injective _ s.injective]
  have h (j : Fin m) : (∃ i, s i = j) ↔ j ∈ S := by simp [S]
  simp [hits, signal, h, Finset.sum_add_distrib, hc]

end DeepThought.QuarterPrior
