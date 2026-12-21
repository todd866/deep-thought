import Mathlib
namespace DeepThought.RecordFeedback
variable {X : Type} (rule : X → Bool)

/-- Read whether the final channel disagrees with a rule on the rest. -/
def write : Equiv.Perm (X × Bool × Bool) where
  toFun s := (s.1, s.2.1, s.2.2 ^^ (s.2.1 ^^ rule s.1))
  invFun s := (s.1, s.2.1, s.2.2 ^^ (s.2.1 ^^ rule s.1))
  left_inv := by rintro ⟨x,b,r⟩; simp
  right_inv := by rintro ⟨x,b,r⟩; simp

def correct : Equiv.Perm (X × Bool × Bool) where
  toFun s := (s.1, s.2.1 ^^ s.2.2, s.2.2)
  invFun s := (s.1, s.2.1 ^^ s.2.2, s.2.2)
  left_inv := by rintro ⟨x,b,r⟩; cases b <;> cases r <;> rfl
  right_inv := by rintro ⟨x,b,r⟩; cases b <;> cases r <;> rfl

theorem transfer (x : X) (b r : Bool) :
    correct (write rule (x,b,r)) = (x,rule x ^^ r,r ^^ (b ^^ rule x)) := by
  cases b <;> cases r <;> simp [write,correct]

theorem exactIff (x : X) (b r : Bool) :
    (correct (write rule (x,b,r))).2.1 = rule x ↔ r = false := by
  rw [transfer]
  cases r <;> simp

theorem restore (x : X) (b : Bool) :
    (write rule).symm (correct.symm (x,rule x,b ^^ rule x)) = (x,b,false) := by
  have h := transfer rule x b false
  simp only [Bool.xor_false, Bool.false_xor] at h
  rw [← h,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
end DeepThought.RecordFeedback
