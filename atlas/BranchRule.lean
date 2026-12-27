import BranchTime

/-! How much of the clock is forced by the computation? -/
namespace DeepThought.BranchRule
open DeepThought.BranchTime

structure Circuit where
  g : Cell → Cell → Equiv.Perm Cell
  out : (n : ℕ) → Word n → ℕ → Cell
  leaf : ∀ (x : Word 0) t, out 0 x t = some x
  blank : ∀ n (x : Word (n+1)), out (n+1) x 0 = none
  step : ∀ n (a b : Word n) t, out (n+1) (a,b) (t+1) =
    g (out n a t) (out n b t) (out (n+1) (a,b) t)

def actual : Circuit where
  g := gate
  out n x t := root n (run n x t)
  leaf x t := by rw [record]; simp [showBit,ready,parity]; rfl
  blank n x := waiting _ _ _ (Nat.succ_pos n)
  step := local_rule

-- Check only height one and two. No timing of the answer is required.
def Safe (q : Cell) (b : Bool) := q = none ∨ q = some b

structure Tests (C : Circuit) : Prop where
  live : ∀ a b : Bool, ∃ t, C.out 1 (a,b) t ≠ none
  pair : ∀ (a b : Bool) t, t ≤ 2 → Safe (C.out 1 (a,b) t) (a ^^ b)
  four : ∀ (x : Word 2) t, t ≤ 3 → Safe (C.out 2 x t) (parity 2 x)

variable {C : Circuit} (ok : Tests C)

theorem passes : Tests actual := by
  have safe (n : ℕ) (x : Word n) (t : ℕ) :
      Safe (actual.out n x t) (parity n x) := by
    change Safe (root n (run n x t)) _
    rw [record]; unfold Safe showBit; split <;> simp
  constructor
  · intro a b
    refine ⟨1,?_⟩
    change root 1 (run 1 (a,b) 1) ≠ none
    erw [first 1 (a,b)]; simp
  · exact fun a b t _ => safe 1 (a,b) t
  · exact fun x t _ => safe 2 x t

include ok

theorem write (a b : Bool) : C.g (some a) (some b) none = some (a ^^ b) := by
  have h := ok.pair a b 1 (by decide)
  erw [C.step,C.leaf,C.leaf,C.blank] at h
  rcases h with e | e
  · have stuck (t : ℕ) : C.out 1 (a,b) t = none := by
      induction t with
      | zero => exact C.blank _ _
      | succ t ih => erw [C.step,C.leaf,C.leaf,ih,e]
    obtain ⟨t,u⟩ := ok.live a b
    exact (u (stuck t)).elim
  exact e

theorem clear (a b : Bool) : C.g (some a) (some b) (some (a ^^ b)) = none := by
  have h := ok.pair a b 2 le_rfl
  erw [C.step,C.leaf,C.leaf,C.step,C.leaf,C.leaf,C.blank,write ok] at h
  rcases h with e | e
  · exact e
  · have bad := (C.g (some a) (some b)).injective (e.trans (write ok a b).symm)
    contradiction

theorem idle : C.g none none none = none := by
  have a := ok.four ((false,false),(false,false)) 1 (by decide)
  have b := ok.four ((true,false),(false,false)) 1 (by decide)
  erw [C.step,C.blank,C.blank] at a
  erw [C.step,C.blank,C.blank,C.blank] at b
  change Safe (C.g none none none) false at a
  change Safe (C.g none none none) true at b
  rcases a with a | a
  · exact a
  · rw [a] at b; simp [Safe] at b

theorem hold (p : Bool) : C.g none none (some p) = some p := by
  have h := ok.four ((p,false),(false,false)) 3 le_rfl
  have one (a b : Bool) : C.out 1 (a,b) 1 = some (a ^^ b) := by
    erw [C.step,C.leaf,C.leaf,C.blank,write ok]
  have two (a b : Bool) : C.out 1 (a,b) 2 = none := by
    erw [C.step,C.leaf,C.leaf,one,clear ok]
  erw [C.step,two,two,C.step,one,one,C.step,C.blank,C.blank,C.blank,idle ok,write ok] at h
  change Safe (C.g none none (some ((p ^^ false) ^^ (false ^^ false)))) ((p ^^ false) ^^ (false ^^ false)) at h
  simp only [Bool.xor_false] at h
  rcases h with e | e
  · have bad := (C.g none none).injective (e.trans (idle ok).symm)
    contradiction
  exact e

theorem forced (n : ℕ) (x : Word n) (t : ℕ) :
    C.out n x t = showBit (ready t n) (parity n x) := by
  induction t generalizing n with
  | zero =>
    cases n with
    | zero => rw [C.leaf]; rfl
    | succ n => rw [C.blank]; simp [showBit,ready]
  | succ t ih =>
    cases n with
    | zero => rw [C.leaf]; simp [ready,showBit,parity]; rfl
    | succ n =>
      rcases x with ⟨a,b⟩
      rw [C.step,ih n a,ih n b,ih (n+1) (a,b),parity,pascal]
      cases ready t n <;> cases ready t (n+1) <;>
        simp [showBit,idle ok,hold ok,write ok,clear ok]

end DeepThought.BranchRule
