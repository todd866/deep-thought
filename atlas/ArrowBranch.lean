import Mathlib
namespace DeepThought.ArrowBranch

-- A reversed pair of overlapping length-five windows would make a length-six palindrome.
set_option synthInstance.maxSize 100000 in
set_option maxHeartbeats 4000000 in
theorem localSix : ∀ a b c d e f g h i j k : Bool,
    ¬ (a = e ∧ b = d) →
    ¬ (b = f ∧ c = e) →
    ¬ (e = i ∧ f = h) →
    ¬ (c = g ∧ d = f) →
    ¬ (f = j ∧ g = i) →
    ¬ (g = k ∧ h = j) →
    ¬ (a = f ∧ b = e ∧ c = d) →
    ¬ (d = i ∧ e = h ∧ f = g) →
    ¬ (c = h ∧ d = g ∧ e = f) →
    ¬ (f = k ∧ g = j ∧ h = i) →
    ¬ (b = g ∧ c = f ∧ d = e) →
    ¬ (d = h ∧ e = g) →
    ¬ (e = j ∧ f = i ∧ g = h) →
    c = i := by
  intro a b c d
  cases a <;> cases b <;> cases c <;> cases d <;> decide

def window (x : ℕ → Bool) (i : ℕ) :=
  (x i,x (i+1),x (i+2),x (i+3),x (i+4))

def rev (w : Bool × Bool × Bool × Bool × Bool) := (w.2.2.2.2,w.2.2.2.1,w.2.2.1,w.2.1,w.1)

theorem forced (x : ℕ → Bool) (h : ∀ i j, window x i ≠ rev (window x j)) (n : ℕ) :
    x (n+2) = x (n+8) := by
  apply localSix (x (n+0)) (x (n+1)) (x (n+2)) (x (n+3)) (x (n+4)) (x (n+5)) (x (n+6)) (x (n+7)) (x (n+8)) (x (n+9)) (x (n+10))
  · rintro ⟨a,b⟩
    apply h (n+0) (n+0)
    simp only [window,rev,Nat.add_assoc]
    norm_num at *
    simp [a,b]
  · rintro ⟨a,b⟩
    apply h (n+1) (n+1)
    simp only [window,rev,Nat.add_assoc]
    norm_num at *
    simp [a,b]
  · rintro ⟨a,b⟩
    apply h (n+4) (n+4)
    simp only [window,rev,Nat.add_assoc]
    norm_num at *
    simp [a,b]
  · rintro ⟨a,b⟩
    apply h (n+2) (n+2)
    simp only [window,rev,Nat.add_assoc]
    norm_num at *
    simp [a,b]
  · rintro ⟨a,b⟩
    apply h (n+5) (n+5)
    simp only [window,rev,Nat.add_assoc]
    norm_num at *
    simp [a,b]
  · rintro ⟨a,b⟩
    apply h (n+6) (n+6)
    simp only [window,rev,Nat.add_assoc]
    norm_num at *
    simp [a,b]
  · rintro ⟨a,b,c⟩
    apply h (n+0) (n+1)
    simp only [window,rev,Nat.add_assoc]
    norm_num at *
    simp [a,b,c]
  · rintro ⟨a,b,c⟩
    apply h (n+3) (n+4)
    simp only [window,rev,Nat.add_assoc]
    norm_num at *
    simp [a,b,c]
  · rintro ⟨a,b,c⟩
    apply h (n+2) (n+3)
    simp only [window,rev,Nat.add_assoc]
    norm_num at *
    simp [a,b,c]
  · rintro ⟨a,b,c⟩
    apply h (n+5) (n+6)
    simp only [window,rev,Nat.add_assoc]
    norm_num at *
    simp [a,b,c]
  · rintro ⟨a,b,c⟩
    apply h (n+1) (n+2)
    simp only [window,rev,Nat.add_assoc]
    norm_num at *
    simp [a,b,c]
  · rintro ⟨a,b⟩
    apply h (n+3) (n+3)
    simp only [window,rev,Nat.add_assoc]
    norm_num at *
    simp [a,b]
  · rintro ⟨a,b,c⟩
    apply h (n+4) (n+5)
    simp only [window,rev,Nat.add_assoc]
    norm_num at *
    simp [a,b,c]

inductive Node where
  | s00101 | s01011 | s10110 | s01100 | s11001 | s10010 | s00010 | s11000 | s10001
  deriving DecidableEq

open Node

def bits : Node → List Bool
  | s00101 => [false,false,true,false,true]
  | s01011 => [false,true,false,true,true]
  | s10110 => [true,false,true,true,false]
  | s01100 => [false,true,true,false,false]
  | s11001 => [true,true,false,false,true]
  | s10010 => [true,false,false,true,false]
  | s00010 => [false,false,false,true,false]
  | s11000 => [true,true,false,false,false]
  | s10001 => [true,false,false,false,true]

def next : Node → Bool → Node
  | s00101, _ => s01011
  | s01011, _ => s10110
  | s10110, _ => s01100
  | s01100, b => if b then s11000 else s11001
  | s11001, _ => s10010
  | s10010, _ => s00101
  | s00010, _ => s00101
  | s11000, _ => s10001
  | s10001, _ => s00010

def edge (s : Node) (b : Bool) := bits s ++ [(bits (next s b)).getLast!]

theorem overlap : ∀ s b, (edge s b).tail = bits (next s b) := by
  intro s b; cases s <;> cases b <;> rfl

theorem oriented : ∀ s b t c, edge s b ≠ (edge t c).reverse := by
  intro s b t c; cases s <;> cases t <;> decide +revert

def route (b : Bool) := if b then 7 else 6
theorem loops : ∀ b : Bool, (fun s => next s b)^[route b] s01100 = s01100 := by
  intro b; cases b <;> rfl

theorem distinct : edge s01100 true ≠ edge s01100 false := by decide

end DeepThought.ArrowBranch
