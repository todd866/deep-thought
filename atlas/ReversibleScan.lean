import ReversibleMajority
namespace DeepThought.ReversibleScan
open DeepThought.ReversibleMajority

variable {S : Type} {k : ℕ} {state : List Bool → S} {read : S → Bool}

def exactScan (k : ℕ) (s : List Bool → S) (f : S → Bool) :=
  ∀ l, List.length l = k → f (s l) = decide (yes l = k)

theorem split_word {a b k : ℕ} (ab : a ≤ b) (bk : b ≤ k) :
    word k a = word b a ++ List.replicate (k-b) false := by
  unfold word
  rw [List.append_assoc, ← List.replicate_add, show b-a+(k-b)=k-a by omega]

theorem separate (r : reversible state) (h : exactScan k state read) :
    Function.Injective (fun i : Fin (k+1) => state (word k i.val)) := by
  have away (a b : Fin (k+1)) (ab : a.val < b.val)
      (e : state (word k a.val) = state (word k b.val)) : False := by
    have bk : b.val ≤ k := by omega
    have len (i : ℕ) (hi : i ≤ b.val) := lengthWord (n := b.val) (k := i) hi
    rw [split_word ab.le bk, split_word le_rfl bk] at e
    have eq := (r _ _ ((len _ ab.le).trans (len _ le_rfl).symm) _).mp e
    let t := List.replicate (k-b.val) true
    have l (i : ℕ) (hi : i ≤ b.val) : (word b.val i ++ t).length = k := by
      rw [List.length_append, len _ hi, List.length_replicate]; omega
    have u := congrArg read ((r _ _ ((len _ ab.le).trans (len _ le_rfl).symm) t).mpr eq)
    have v : yes t = k-b.val := by simp [yes,t]
    rw [h _ (l _ ab.le), h _ (l _ le_rfl), plus, plus, yesWord, yesWord, v,
        decide_eq_false (by omega : ¬ a.val + (k-b.val) = k),
        decide_eq_true (by omega : b.val + (k-b.val) = k)] at u
    contradiction
  intro i j eq
  rcases lt_trichotomy i.val j.val with a|a|a
  · exact (away i j a eq).elim
  · exact Fin.ext a
  · exact (away j i a eq.symm).elim

theorem lower [Fintype S] (r : reversible state) (h : exactScan k state read) :
    k+1 ≤ Fintype.card S := by
  simpa using Fintype.card_le_of_injective _ (separate r h)

open scoped Fin.CommRing
def dial (k : ℕ) (l : List Bool) : Fin (k+1) := ↑(yes l)

theorem invertible (k : ℕ) : reversible (dial k) := by
  intro x y _ t
  simp [dial, plus]

theorem attained (k : ℕ) :
    exactScan k (dial k) (fun v => decide (v.val = k)) := by
  intro l hl
  have e : yes l < k+1 := by
    have a := List.count_le_length (a := true) (l := l)
    unfold yes
    omega
  simp [dial, Fin.val_natCast, Nat.mod_eq_of_lt e]

end DeepThought.ReversibleScan
