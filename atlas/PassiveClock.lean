import PeakStarts
namespace DeepThought.PassiveClock
open DeepThought.PeakMemory DeepThought.PeakStarts Finset
variable {S : Type} [DecidableEq S]

theorem after_plus {u d : S → S} {b : S} {p : S → Bool} {n : ℕ}
    (h : Exact u d b p (n+1)) : Exact u d (u b) p n := by
  have sub (k : ℕ) :
      (reach u d (u b) k).1 ⊆ (reach u d b (k+1)).1 ∧
      (reach u d (u b) k).2 ⊆ (reach u d b (k+1)).2 := by
    induction k with
    | zero => simp [reach]
    | succ k ih => exact ⟨image_mono u (union_subset_union ih.1 ih.2),image_mono d ih.1⟩
  intro k hk
  obtain ⟨a,c⟩ := h (k+1) (by omega)
  exact ⟨fun x hx => a x ((sub k).1 hx),fun x hx => c x ((sub k).2 hx)⟩

-- An advance repairs a dip. Thus some active state must move.
theorem repair {u d : S → S} {b : S} {p : S → Bool} {n : ℕ}
    (h : Exact u d b p (n+2)) : u (d b) ≠ d b := by
  have a := (h 1 (by omega)).2 (d b) (by simp [reach])
  have c := (h 2 (by omega)).1 (u (d b)) (by simp [reach])
  intro e
  rw [e,a] at c
  contradiction

-- The passive register merely selects which readout p is used.
theorem active_bound [Fintype S] [Nonempty S] {A : Type}
    (U D : Equiv.Perm S) (p : A → S → Bool) (n : ℕ)
    (full : ∀ b, ∃ a, Exact U D b (p a) (n+2)) :
    2 * Nat.fib (n+3) ≤ Fintype.card S := by
  obtain ⟨x⟩ := ‹Nonempty S›
  obtain ⟨a,h⟩ := full x
  let b := D x
  have moved : U b ≠ b := repair h
  obtain ⟨c,hc⟩ := full b
  have both : ∀ z ∈ ({U b,b} : Set S), Exact U D z (p c) (n+1) := by
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl|hz
    · exact after_plus hc
    · have e : z = b := hz
      subst z
      exact fun k hk => hc k (by omega)
  have bd := packing both U.injective D.injective
  rw [Set.ncard_pair moved,mul_comm] at bd
  exact bd

-- Use a uniform permutation as the active register. Its entry at the
-- fixed address a is the logical state. No step reads a.
def advance (U : Equiv.Perm S) : Equiv.Perm (Equiv.Perm S) where
  toFun b := b.trans U
  invFun b := b.trans U.symm
  left_inv := by intro b; ext; simp
  right_inv := by intro b; ext; simp

omit [DecidableEq S] in
theorem route (U D : Equiv.Perm S) (b : Equiv.Perm S) (a : S) (cs : List Bool) :
    run (advance U) (advance D) b cs a = run U D (b a) cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => cases c <;> simp [run,advance] at * <;> exact ih

variable [Fintype S]
theorem lifted (U D : Equiv.Perm S) (p : S → Bool) (a : S) (b : Equiv.Perm S)
    {N : ℕ} (h : Exact U D (b a) p N) :
    Exact (advance U) (advance D) b (fun f => p (f a)) N := by
  have sub (k : ℕ) :
      (∀ f ∈ (reach (advance U) (advance D) b k).1, f a ∈ (reach U D (b a) k).1) ∧
      (∀ f ∈ (reach (advance U) (advance D) b k).2, f a ∈ (reach U D (b a) k).2) := by
    induction k with
    | zero => simp [reach]
    | succ k ih =>
      constructor
      · intro f hf
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hf
        exact mem_image_of_mem U (mem_union.mpr ((mem_union.mp hv).imp (ih.1 v) (ih.2 v)))
      · intro f hf
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hf
        exact mem_image_of_mem D (ih.1 v hv)
  intro k hk
  exact ⟨fun f hf => (h k hk).1 _ ((sub k).1 f hf),
    fun f hf => (h k hk).2 _ ((sub k).2 f hf)⟩

def slot (s a : S) := univ.filter (fun b : Equiv.Perm S => b a = s)

theorem fair (s a c : S) : (slot s a).card = (slot s c).card := by
  let e : Equiv.Perm (Equiv.Perm S) :=
    { toFun := fun b => (Equiv.swap a c).trans b
      invFun := fun b => (Equiv.swap a c).trans b
      left_inv := by intro b; ext; simp
      right_inv := by intro b; ext; simp }
  apply card_equiv e
  intro b
  simp [slot,e]

theorem full_support (U D : Equiv.Perm S) (p : S → Bool) (s : S)
    {N : ℕ} (h : Exact U D s p N) (b : Equiv.Perm S) :
    Exact (advance U) (advance D) b (fun f => p (f (b.symm s))) N := by
  apply lifted
  rwa [Equiv.apply_symm_apply]

-- Stronger contract: arbitrary updates of the logical state, with a
-- single active configuration that can represent every logical value.
omit [DecidableEq S] in

theorem universal_size {A B : Type} [Fintype B] (read : A → B → S)
    (b : B) (surj : Function.Surjective (fun a => read a b))
    (act : Equiv.Perm S → B → B)
    (law : ∀ t a, read a (act t b) = t (read a b)) :
    (Fintype.card S).factorial ≤ Fintype.card B := by
  have inj : Function.Injective (fun t => act t b) := by
    intro t u eq
    ext x
    obtain ⟨a,rfl⟩ := surj x
    exact (law t a).symm.trans ((congrArg (read a) eq).trans (law u a))
  classical
  simpa [Fintype.card_perm] using Fintype.card_le_of_injective _ inj

omit [Fintype S] in
theorem pair_read {A : Type} (U D : S → S) (p : A → S → Bool) (n : ℕ)
    (full : ∀ b, ∃ a, Exact U D b (p a) (n+1)) (b : S) (c : Bool) :
    decide ((if c then U else D) b = U b) = c := by
  obtain ⟨a,h⟩ := full b
  have t := (h 1 (by omega)).1 (U b) (by simp [reach])
  have f := (h 1 (by omega)).2 (D b) (by simp [reach])
  have ne : D b ≠ U b := by intro e; rw [e,t] at f; contradiction
  cases c <;> simp [ne]

omit [Fintype S] in
theorem no_fixed {A : Type} (U D : Equiv.Perm S) (p : A → S → Bool) (n : ℕ)
    (full : ∀ b, ∃ a, Exact U D b (p a) (n+2)) (b : S) : U b ≠ b := by
  obtain ⟨a,h⟩ := full (D.symm b)
  simpa using repair h

end DeepThought.PassiveClock
