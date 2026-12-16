import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Function.Iterate
import Mathlib.Logic.Equiv.Fin.Basic

/-! The full dynamics keeps a two-sided tape and a reversible hidden state.
The observer retains only the stream from the current time onward. Each
reported bit combines the tape cell and a readout of the hidden state.
The resulting loss of history is exactly quantifiable at every horizon. -/

namespace DeepThought.CommitTape

abbrev Tape := ℤ → Bool
abbrev Record := ℕ → Bool
abbrev State (X : Type*) := Tape × X

variable {X : Type*}

/-- Advance the head and the hidden dynamics. The cell just consumed can
still be accessed one place to the left of the new head. -/
def step (F : X ≃ X) : State X ≃ State X where
  toFun s := (fun i => s.1 (i+1), F s.2)
  invFun s := (fun i => s.1 (i-1), F.symm s.2)
  left_inv s := by simp
  right_inv s := by simp

theorem step_bijective (F : X ≃ X) : Function.Bijective (step F) := (step F).bijective

def future (F : X ≃ X) (read : X → Bool) (s : State X) : Record :=
  fun j => s.1 j ^^ read (F^[j] s.2)

def drop (r : Record) : Record := fun j => r (j+1)

theorem future_step (F : X ≃ X) (read : X → Bool) (s : State X) :
    future F read (step F s) = drop (future F read s) := by
  funext j
  simp only [future, step, Equiv.coe_fn_mk, drop, Int.natCast_succ, Function.iterate_succ_apply]

theorem future_iterate (F : X ≃ X) (read : X → Bool) (s : State X) (n : ℕ) :
    future F read ((step F)^[n] s) = drop^[n] (future F read s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, ih, future_step, Function.iterate_succ_apply]

theorem drop_surjective : Function.Surjective drop := by
  intro r
  exact ⟨fun j => r (j-1), rfl⟩

theorem drop_not_injective : ¬ Function.Injective drop := by
  intro h
  have same := h (a₁ := fun _ => false) (a₂ := fun j => decide (j = 0)) (by funext j; simp [drop])
  exact Bool.false_ne_true (congrFun same 0)

/-- The full tape is an input. Every stream can be encoded even for a
specified initial hidden state and a specified readout. -/
theorem future_surjective_at (F : X ≃ X) (read : X → Bool) (x : X) :
    Function.Surjective (fun t : Tape => future F read (t,x)) := by
  intro r
  refine ⟨fun i => r i.toNat ^^ read (F^[i.toNat] x), ?_⟩
  funext j
  simp [future]

theorem future_surjective [Nonempty X] (F : X ≃ X) (read : X → Bool) :
    Function.Surjective (future F read) := by
  intro r
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨t, ht⟩ := future_surjective_at F read x r
  exact ⟨(t,x), ht⟩

theorem future_not_injective [Nonempty X] (F : X ≃ X) (read : X → Bool) :
    ¬ Function.Injective (future F read) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  intro inj
  let a : Tape := fun _ => false
  let b : Tape := fun i => match i with
    | .ofNat _ => false
    | .negSucc _ => true
  have eq : future F read (a,x) = future F read (b,x) := rfl
  exact Bool.false_ne_true (congrFun (congrArg Prod.fst (inj eq)) (Int.negSucc 0))

/-- Holding the tape fixed isolates exactly what the hidden orbit contributes. -/
theorem same_tape_iff (F G : X ≃ X) (read : X → Bool) (t : Tape) (x y : X) :
    future F read (t,x) = future G read (t,y) ↔
      ∀ j : ℕ, read (F^[j] x) = read (G^[j] y) := by
  simp only [funext_iff, future, Bool.xor_right_inj]

theorem same_initial (F G : X ≃ X) (read : X → Bool) (t : Tape) (x : X) (h : F = G) :
    future F read (t,x) = future G read (t,x) := by rw [h]

theorem first_bit_changes (F G : X ≃ X) (read : X → Bool) (t : Tape)
    {x y : X} (h : read x ≠ read y) :
    future F read (t,x) 0 ≠ future G read (t,y) 0 := by
  simpa only [future, Function.iterate_zero_apply, ne_eq, Bool.xor_right_inj] using h

theorem drop_iterate (n : ℕ) (r : Record) (i : ℕ) : drop^[n] r i = r (i+n) := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, ih]; rfl

theorem read_at_step (F : X ≃ X) (read : X → Bool) (s : State X) (n : ℕ) :
    future F read ((step F)^[n] s) 0 = future F read s n := by
  rw [future_iterate, drop_iterate, Nat.zero_add]

abbrev Predecessors (n : ℕ) (r : Record) := {s : Record // drop^[n] s = r}

def prepend {n : ℕ} (w : Fin n → Bool) (r : Record) : Record :=
  fun i => if h : i < n then w ⟨i,h⟩ else r (i-n)

theorem drop_prepend {n : ℕ} (w : Fin n → Bool) (r : Record) :
    drop^[n] (prepend w r) = r := by
  funext i
  rw [drop_iterate]
  simp [prepend]

/-- A forgotten prefix is exactly the extra data that reconstructs the record. -/
def histories (n : ℕ) (r : Record) : Predecessors n r ≃ (Fin n → Bool) where
  toFun s := fun i => s.val i
  invFun w := ⟨prepend w r, drop_prepend w r⟩
  left_inv s := by
    apply Subtype.ext
    funext i
    by_cases h : i < n
    · simp [prepend, h]
    · have eq := congrFun s.property (i-n)
      rw [drop_iterate, Nat.sub_add_cancel (Nat.le_of_not_gt h)] at eq
      simpa [prepend, h] using eq.symm
  right_inv w := by funext i; simp [prepend, i.isLt]

theorem prefix_recovers (n : ℕ) (s : Record) :
    prepend (fun i : Fin n => s i) (drop^[n] s) = s :=
  congrArg Subtype.val ((histories n (drop^[n] s)).symm_apply_apply ⟨s,rfl⟩)

theorem predecessor_count (n : ℕ) (r : Record) : Nat.card (Predecessors n r) = 2^n := by
  rw [Nat.card_congr (histories n r), Nat.card_eq_fintype_card,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Any exact decoder using a finite auxiliary store needs at least 2^n
distinct storage states after n drops, even for a fixed remaining stream. -/
theorem recovery_cost {A : Type*} [Fintype A] (n : ℕ) (r : Record)
    (save : Record → A) (restore : A → Record → Record)
    (recover : ∀ s, drop^[n] s = r → restore (save s) r = s) :
    2^n ≤ Fintype.card A := by
  let e := (histories n r).symm
  have inj : Function.Injective (fun w => save (e w).val) := by
    intro a b h
    apply e.injective
    apply Subtype.ext
    exact (recover _ (e a).property).symm.trans
      ((congrArg (fun v => restore v r) h).trans (recover _ (e b).property))
  simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
    Fintype.card_le_of_injective _ inj

/-- Even horizon-dependent encoders and decoders cannot use one bounded
finite store to recover the earlier stream after arbitrarily many steps. -/
theorem no_bounded_store (A : Type*) [Fintype A] :
    ¬ (∀ n : ℕ, ∃ (save : Record → A) (restore : A → Record → Record),
      ∀ s, restore (save s) (drop^[n] s) = s) := by
  intro works
  obtain ⟨save, restore, h⟩ := works (Fintype.card A)
  apply Nat.lt_two_pow_self.not_ge
  exact recovery_cost (Fintype.card A) (fun _ => false) save restore
    (fun s hs => by rw [← hs]; exact h s)

end DeepThought.CommitTape
