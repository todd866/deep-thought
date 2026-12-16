import KickDense
import Mathlib.Data.Nat.Pairing

/-! The channel still protects a whole binary stream as an exact
set-theoretic answer. Reading it requires an infinite tail test. -/
namespace DeepThought.KickTail
open Function ArrayLine ArrayIntegral KickFront KickDense
noncomputable section
open scoped Classical
variable {A : Type*}

def Agree (x y : Space) := ∃ b : ℤ, ∀ j ≥ b, x j = y j

theorem changes (x : Space) (i : ℤ) : Agree (KickFront.flip x i) x := by
  exact ⟨i+1,fun j hj => update_of_ne (show j ≠ i by omega) _ _⟩

theorem rewind (t : ℕ) {x y : Space} (h : Agree x y) :
    Agree (prev^[t] x) (prev^[t] y) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    obtain ⟨b,hb⟩ := ih
    rw [iterate_succ_apply',iterate_succ_apply']
    exact ⟨b,fun j hj => by simp only [prev,hb j hj,hb (j+1) (by omega)]⟩

theorem survives (t : ℕ) (f : Space → A) (stable : ∀ x y, Agree x y → f x = f y) :
    Protected t f := by
  have restore := (show LeftInverse prev ArrayLine.next from undo).iterate t
  refine ⟨f ∘ prev^[t],fun x z ok => ?_⟩
  rcases ok with rfl | ⟨i,rfl⟩ | ⟨i,rfl⟩
  · rw [comp_apply,restore x]
  · rw [comp_apply,restore]
    exact stable _ _ (changes x i)
  · rw [comp_apply,stable _ _ (rewind t (changes _ i)),restore x]

def eventuallyOn (x : Space) (k : ℕ) :=
  ∃ b : ℕ, ∀ j ≥ b, (x (Nat.pair k j)).1 = true

def read (x : Space) : Bits := fun k => decide (eventuallyOn x k)

def prepare (u : Bits) : Space := fun i => (u (Nat.unpair i.toNat).1,false)

theorem transfer (k : ℕ) {x y : Space} (h : Agree x y) (yes : eventuallyOn x k) :
    eventuallyOn y k := by
  obtain ⟨b,hb⟩ := h
  obtain ⟨c,hc⟩ := yes
  refine ⟨max b.toNat c,fun j hj => ?_⟩
  have size := Nat.right_le_pair k j
  rw [← hb (Nat.pair k j) (by omega)]
  exact hc j (by omega)

theorem safe (t : ℕ) : Protected t read := by
  apply survives
  intro x y h
  funext k
  have other : Agree y x := by
    obtain ⟨b,hb⟩ := h
    exact ⟨b,fun j hj => (hb j hj).symm⟩
  unfold read
  rw [propext (show eventuallyOn x k ↔ eventuallyOn y k from ⟨transfer k h,transfer k other⟩)]

theorem right_inverse (u : Bits) : read (prepare u) = u := by
  funext k
  have h : eventuallyOn (prepare u) k ↔ u k = true := by
    constructor
    · rintro ⟨j,hj⟩
      simpa [prepare] using hj j le_rfl
    · intro e
      exact ⟨0,fun j _ => by simp [prepare,e]⟩
  simp [read,h]

theorem nowhere (y : Space) : ¬ ContinuousAt read y := by
  intro cont
  have eq (u : Bits) : u = read y := (right_inverse u).symm.trans (rigid (safe 1) cont _)
  have bad : false = true := congrFun ((eq (fun _ => false)).trans (eq (fun _ => true)).symm) 0
  contradiction

/-- Every pair of messages, even two different infinite streams, can
match the same prescribed finite observation at the initial time. -/
theorem every_window (y : Space) (s : Finset ℤ) (u : Bits) :
    ∃ z, read z = u ∧ ∀ j ∈ s, z j = y j := by
  let z : Space := fun j => if j ∈ s then y j else prepare u j
  obtain ⟨m,hm⟩ := s.bddAbove
  have agree : Agree z (prepare u) := by
    refine ⟨m+1,fun j hj => ?_⟩
    have out : j ∉ s := fun h => by have := hm h; omega
    simp [z,out]
  refine ⟨z,?_,fun j hj => by simp [z,hj]⟩
  have reverse : Agree (prepare u) z := by
    obtain ⟨b,hb⟩ := agree
    exact ⟨b,fun j hj => (hb j hj).symm⟩
  rw [← right_inverse u]
  funext k
  simp only [read,show eventuallyOn z k ↔ eventuallyOn (prepare u) k from
    ⟨transfer k agree,transfer k reverse⟩]

end
end DeepThought.KickTail
