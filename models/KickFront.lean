import ArrayFibre
import Mathlib.Data.Finset.Max
import Mathlib.Logic.Relation

/-! A flip of the second cell at i propagates to the right. Its leading
edge can change a chosen first cell without affecting anything farther
right. The single-fault channel is on the full two-sided integer line. -/
namespace DeepThought.KickFront
open Function ArrayLine
variable {A : Type*}

def flip (x : Space) (i : ℤ) : Space := update x i ((x i).1,!(x i).2)

def Can (t : ℕ) (x z : Space) :=
  z = ArrayLine.next^[t] x ∨ (∃ i, z = ArrayLine.next^[t] (flip x i)) ∨
    ∃ i, z = flip (ArrayLine.next^[t] x) i

def Protected (t : ℕ) (label : Space → A) :=
  ∃ judge : Space → A, ∀ x z, Can t x z → judge z = label x

/-- One edge joins two reported endpoints from the same preparation.
A longer chain compares different possible runs. -/
def Edge (t : ℕ) (z w : Space) := ∃ x, Can t x z ∧ Can t x w
abbrev Linked (t : ℕ) := Relation.ReflTransGen (Edge t)

theorem pre (t : ℕ) (x : Space) (i : ℤ) :
    Edge t (ArrayLine.next^[t] x) (ArrayLine.next^[t] (flip x i)) :=
  ⟨x,.inl rfl,.inr (.inl ⟨i,rfl⟩)⟩

theorem post (t : ℕ) (z : Space) (i : ℤ) : Edge t z (flip z i) := by
  have back : ArrayLine.next^[t] (prev^[t] z) = z :=
    (show LeftInverse ArrayLine.next prev from redo).iterate t z
  exact ⟨prev^[t] z,.inl back.symm,.inr (.inr ⟨i,by rw [back]⟩)⟩

/-- At time t the rightmost discrepancy is a change of the second
cell alone at i+t. -/
def Front (x y : Space) (i : ℤ) :=
  (x i).1 = (y i).1 ∧ (!(x i).2) = (y i).2 ∧ ∀ j > i, x j = y j

theorem begin_at (x : Space) (i : ℤ) : Front x (flip x i) i := by
  unfold Front flip
  rw [update_self]
  exact ⟨rfl,rfl,fun _ h => (update_of_ne h.ne' _ _).symm⟩

theorem propagate {x y : Space} {i : ℤ} (h : Front x y i) :
    Front (ArrayLine.next x) (ArrayLine.next y) (i+1) := by
  obtain ⟨a,b,after⟩ := h
  refine ⟨congrArg Prod.snd (after (i+1) (by omega)),?_,?_⟩
  · simp only [ArrayLine.next,add_sub_cancel_right,a,← b]
    cases (y i).1 <;> cases (x i).2 <;> rfl
  · intro j hj
    simp only [ArrayLine.next,after j (by omega),after (j-1) (by omega)]

theorem wave (x : Space) (i : ℤ) (t : ℕ) :
    Front (ArrayLine.next^[t] x) (ArrayLine.next^[t] (flip x i)) (i+t) := by
  induction t with
  | zero => simpa using begin_at x i
  | succ t ih =>
    rw [iterate_succ_apply',iterate_succ_apply',Int.natCast_succ,← add_assoc]
    exact propagate ih

theorem target (x : Space) (j : ℤ) (t : ℕ) :
    let a := ArrayLine.next^[t+1] x
    let b := ArrayLine.next^[t+1] (flip x (j-t))
    (!(a j).1) = (b j).1 ∧ ∀ k > j, (a k).1 = (b k).1 := by
  have h := wave x (j-t) t
  rw [sub_add_cancel] at h
  dsimp only
  rw [iterate_succ_apply',iterate_succ_apply']
  exact ⟨h.2.1,fun k hk => congrArg Prod.snd (h.2.2 k hk)⟩

end DeepThought.KickFront
