import Selector
namespace DeepThought.PairSensor
open DeepThought.Selector
noncomputable section
abbrev Bits (n : ℕ) := Fin n → ZMod 2
variable {n b : ℕ}

/-- A common centre and either zero or one flip describe each endpoint.
Distinct choices give exactly the edges and face diagonals of the cube. -/
def step : Option (Fin n) → Bits n
  | none => 0
  | some i => fun j => if j = i then 1 else 0

def cells (x : Bits n) := fun i => if x i = 0 then east else probe
def readBits (y : Fin n → Tag) : Bits n := fun i => if y i = 4 then 1 else 0
def switches (x y : Bits n) := fun i => if x i = y i then (0 : Fin 3) else 1

theorem response (x y : Bits n) :
    batch (switches x y) (cells x) = batch (fun _ => 0) (cells y) := by
  funext i
  simp only [batch, switches, cells]
  generalize x i = a
  generalize y i = d
  revert a d
  decide

theorem read_reset (x : Bits n) :
    readBits (batch (fun _ => 0) (cells x)) = x := by
  funext i
  simp only [readBits, batch, cells]
  exact (by decide : ∀ a : ZMod 2, (if emit 0 (if a = 0 then east else probe) = 4 then (1 : ZMod 2) else 0) = a) (x i)

def Works (record : Bits n → Bits b) (alarm : Bits b → (Fin n → Tag) → Bool) :=
  ∀ (x : Bits n) (i j : Option (Fin n)),
    alarm (record (x + step i))
      (batch (switches (x + step i) (x + step j)) (cells (x + step i))) =
      decide (i ≠ j)

theorem separates {record : Bits n → Bits b} {alarm} (h : Works record alarm)
    (x : Bits n) : Function.Injective (fun i => record (x + step i)) := by
  intro i j eq
  change record (x + step i) = record (x + step j) at eq
  by_contra ne
  have a := h x i j
  have d := h x j j
  rw [response, eq] at a
  rw [response] at d
  simp [d,ne] at a

def checksum (c : Option (Fin n) → Bits b) (x : Bits n) : Bits b :=
  ∑ i, x i • (c (some i) - c none)

theorem shifted (c : Option (Fin n) → Bits b) (x : Bits n) (i : Option (Fin n)) :
    checksum c (x + step i) = checksum c x + (c i - c none) := by
  cases i with
  | none => simp [step]
  | some j =>
    simp [checksum, step, add_smul, Finset.sum_add_distrib, ite_smul]

theorem exactBudget :
    (∃ (record : Bits n → Bits b), ∃ alarm, Works record alarm) ↔ n + 1 ≤ 2 ^ b := by
  constructor
  · rintro ⟨_,_,h⟩
    simpa [Bits, ZMod.card] using Fintype.card_le_of_injective _ (separates h 0)
  · intro h
    have size : Fintype.card (Option (Fin n)) ≤ Fintype.card (Bits b) := by
      simpa [Bits, ZMod.card] using h
    obtain ⟨c⟩ := Function.Embedding.nonempty_of_card_le size
    refine ⟨checksum c, fun r y => decide (r ≠ checksum c (readBits y)), ?_⟩
    intro x i j
    dsimp only
    rw [response, read_reset, shifted, shifted]
    simp

theorem ten :
    (∃ (record : Bits 10 → Bits b), ∃ alarm, Works record alarm) ↔ 4 ≤ b := by
  rw [exactBudget]
  change 2^3 + 3 ≤ 2^b ↔ _
  constructor
  · intro h
    by_contra! e
    interval_cases b <;> norm_num at h
  · intro h
    exact le_trans (by decide : 2^3 + 3 ≤ (2:ℕ)^4) (Nat.pow_le_pow_right (by decide) h)
end
end DeepThought.PairSensor
