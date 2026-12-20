import PairSensor
namespace DeepThought.TripleSensor
open DeepThought.PairSensor DeepThought.Selector
noncomputable section
variable {n b : ℕ}

def unitAt (i : Fin n) := step (some i)
def tip (x : Bits n) (i : Fin n) := x + unitAt i

/-- Relative to the first endpoint the second toggles i, j and optionally k.
Repetitions cancel. With k absent this includes reset and every pair. -/
def Works (record : Bits n → Bits b) (alarm : Bits b → (Fin n → Tag) → Bool) :=
  ∀ (x : Bits n) (i j : Fin n) (k : Option (Fin n)),
    alarm (record (tip x i))
      (batch (switches (tip x i) (tip x j + step k)) (cells (tip x i))) =
      decide (i ≠ j ∨ k ≠ none)

theorem distinct {record : Bits n → Bits b} {alarm} (h : Works record alarm)
    (x : Bits n) (i j : Fin n) (k : Option (Fin n))
    (eq : record (tip x i) = record (tip x j + step k)) :
    i = j ∧ k = none := by
  have a := h x i j k
  have d := h (x + step k) j j none
  rw [response, eq] at a
  rw [response] at d
  have shift : tip (x + step k) j = tip x j + step k := add_right_comm _ _ _
  rw [shift] at d
  rw [show step (n := n) none = 0 from rfl, add_zero] at d
  rw [d] at a
  simpa using a.symm

def star (p : Fin n) (u : Bool × Fin n) : Bits n :=
  tip (if u.1 then unitAt p else 0) u.2

theorem doubleStar {record : Bits n → Bits b} {alarm} (h : Works record alarm)
    (p : Fin n) : Function.Injective (fun u => record (star p u)) := by
  have cross (i j : Fin n) : record (tip 0 i) ≠ record (tip (unitAt p) j) := by
    intro e
    have t : tip (unitAt p) j = tip 0 j + step (some p) := by
      simp [tip,unitAt,add_comm]
    rw [t] at e
    exact (Option.some_ne_none p) (distinct h 0 i j (some p) e).2
  have same (x : Bits n) (i j : Fin n) (e : record (tip x i) = record (tip x j)) :
      i = j := (distinct h x i j none (by simpa [step] using e)).1
  rintro ⟨a,i⟩ ⟨d,j⟩ e
  cases a <;> cases d <;> simp only [star, Bool.false_eq_true, ↓reduceIte] at e
  · rw [same _ _ _ e]
  · exact (cross _ _ e).elim
  · exact (cross _ _ e.symm).elim
  · rw [same _ _ _ e]

def signatureOf (c : Fin n ↪ Bits b) (x : Bits n) : ZMod 2 × Bits b :=
  (∑ i, x i, ∑ i, x i • c i)

theorem shift (c : Fin n ↪ Bits b) (x : Bits n) (i : Fin n) :
    signatureOf c (tip x i) = signatureOf c x + (1, c i) := by
  simp [signatureOf, tip, unitAt, step, add_smul, Finset.sum_add_distrib, ite_smul]

theorem exactBudget (hn : 0 < n) :
    (∃ (record : Bits n → Bits (b+1)), ∃ alarm, Works record alarm) ↔ n ≤ 2 ^ b := by
  constructor
  · rintro ⟨_,_,h⟩
    have t := Fintype.card_le_of_injective _ (doubleStar h ⟨0, hn⟩)
    simp [Bits,ZMod.card,pow_succ] at t
    omega
  · intro h
    obtain ⟨c⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin n) ≤ Fintype.card (Bits b) by simpa [Bits,ZMod.card] using h)
    let e := Fintype.equivOfCardEq
      (show Fintype.card (ZMod 2 × Bits b) = Fintype.card (Bits (b+1)) by
        simp [Bits,ZMod.card,pow_succ,mul_comm])
    refine ⟨fun x => e (signatureOf c x),
      fun r y => decide (r ≠ e (signatureOf c (readBits y))), ?_⟩
    intro x i j k
    dsimp only
    rw [response, read_reset]
    cases k with
    | none => simp only [step,add_zero,shift]; simp
    | some k =>
      have diff : signatureOf c (tip x i) ≠ signatureOf c (tip x j + step (some k)) := by
        change signatureOf c (tip x i) ≠ signatureOf c (tip (tip x j) k)
        rw [shift,shift,shift]
        intro eq
        have t := congrArg Prod.fst eq
        simp only [Prod.fst_add] at t
        exact one_ne_zero (add_left_cancel (t.symm.trans (add_zero _).symm))
      simp [diff]

theorem allBudgets (hn : 0 < n) :
    (∃ (record : Bits n → Bits b), ∃ alarm, Works record alarm) ↔ 2*n ≤ 2^b := by
  cases b with
  | zero =>
    constructor
    · rintro ⟨_,_,h⟩
      simpa [Bits,ZMod.card] using Fintype.card_le_of_injective _ (doubleStar h ⟨0,hn⟩)
    · simp; omega
  | succ b => rw [exactBudget hn,pow_succ]; omega

theorem detect {record : Bits n → Bits b} {alarm} (h : Works record alarm)
    (z : Bits n) (i j : Fin n) (k : Option (Fin n)) :
    alarm (record z)
      (batch (switches z (z + unitAt i + unitAt j + step k)) (cells z)) =
        decide (i ≠ j ∨ k ≠ none) := by
  have e : tip (z + unitAt i) i = z := by
    funext d
    simp only [tip, Pi.add_apply, add_assoc]
    have two : ∀ a : ZMod 2, a + a = 0 := by decide
    rw [two,add_zero]
  have a := h (z + unitAt i) i j k
  rw [e] at a
  exact a

/-- At a power of two, every budget that can cover pairs can also cover
triples after redesigning the record. The same record need not suffice. -/
theorem noExtraBit (m : ℕ) :
    (∃ (r : Bits (2^m) → Bits b), ∃ a, PairSensor.Works r a) ↔
    (∃ (r : Bits (2^m) → Bits b), ∃ a, Works r a) := by
  rw [PairSensor.exactBudget, allBudgets (by positivity)]
  constructor
  · intro h
    have lt : m < b := by
      by_contra! e
      have := Nat.pow_le_pow_right (by decide : 0 < 2) e
      omega
    rw [mul_comm, ← pow_succ]
    exact Nat.pow_le_pow_right (by decide) lt
  · have : 0 < (2:ℕ)^m := by positivity
    omega
end
end DeepThought.TripleSensor
