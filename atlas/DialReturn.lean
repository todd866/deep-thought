import DialEvent

namespace DeepThought.DialReturn
open DeepThought.DialEvent

variable {M S A B : Type}

-- A lap may be any permutation of memory. Its first return is bounded.
theorem returns [Fintype M] (p : Equiv.Perm M) (b : M) :
    ∃ k : ℕ, 0 < k ∧ k ≤ Fintype.card M ∧ p^[k] b = b := by
  by_contra! bad
  let f : Fin (Fintype.card M + 1) → M := fun i => p^[i.val] b
  have strict (i j : Fin (Fintype.card M + 1)) (lt : i.val < j.val)
      (eq : f i = f j) : False := by
    apply bad (j.val-i.val) (by omega) (by omega)
    apply (p.injective.iterate i.val)
    rw [← Function.iterate_add_apply, Nat.add_sub_of_le lt.le]
    exact eq.symm
  have inj : Function.Injective f := by
    intro i j h
    rcases lt_trichotomy i.val j.val with l|l|l
    · exact (strict i j l h).elim
    · exact Fin.ext l
    · exact (strict j i l h.symm).elim
  have := Fintype.card_le_of_injective f inj
  simp at this

def joint (step : Equiv.Perm S) (see : S → A) (update : A → Equiv.Perm M) :
    Equiv.Perm (S × M) where
  toFun z := (step z.1, update (see z.1) z.2)
  invFun z := (step.symm z.1, (update (see (step.symm z.1))).symm z.2)
  left_inv := by intro z; simp
  right_inv := by intro z; simp

theorem factor [Fintype S] [Fintype M] (step : Equiv.Perm S) (see : S → A)
    (update : A → Equiv.Perm M) (blank : M) (out : M → A → B) (want : S → B)
    (ok : ∀ s, ∃ start : ℕ, ∀ t : ℕ, start ≤ t →
      let z := (joint step see update)^[t] (s,blank)
      out z.2 (see z.1) = want z.1) :
    ∀ s, out blank (see s) = want s := by
  intro s
  obtain ⟨start,h⟩ := ok s
  let p := joint step see update
  obtain ⟨k,hk,_,he⟩ := returns p (s,blank)
  have loop (r : ℕ) : p^[r*k] (s,blank) = (s,blank) := by
    induction r with
    | zero => simp
    | succ r ih => rw [Nat.succ_mul,Function.iterate_add_apply,he,ih]
  have ht := h (start*k) (Nat.le_mul_of_pos_right _ hk)
  change out (p^[start*k] (s,blank)).2 (see (p^[start*k] (s,blank)).1) =
    want (p^[start*k] (s,blank)).1 at ht
  rw [loop] at ht
  exact ht

-- Even allowing a different memory permutation for each closed tour.
theorem dial [Fintype M] {n m d : ℤ} (hm : 0 < m) (hd : m < d) (hu : d < n)
    (blank : M) (out : M → Option Bool → Bool → ℤ)
    (lap : ℤ → ℤ → Equiv.Perm M) :
    ∃ a b : ℤ, (b = a+d ∨ a = b+d) ∧
      ∃ k : ℕ, 0 < k ∧ k ≤ Fintype.card M ∧
      out ((lap a b)^[k] blank) (save n m b) (decide (b%(2*n) < n)) ≠ output n m a b := by
  by_contra! good
  have instant : ∀ a b : ℤ, (b = a+d ∨ a = b+d) →
      out blank (save n m b) (decide (b%(2*n) < n)) = output n m a b := by
    intro a b h
    obtain ⟨k,hk,le,e⟩ := returns (lap a b) blank
    simpa only [e] using good a b h k hk le
  obtain ⟨a,b,_,ne,_⟩ := minimal hm hd hu (fun _ => ()) (fun _ => out blank) instant
  exact ne (Subsingleton.elim a b)

end DeepThought.DialReturn
