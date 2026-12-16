import KickFront

/-! Reverse a run that may have been disturbed once, even during the
interval. The possible discrepancy is confined to a finite block. -/
namespace DeepThought.KickSpread
open ArrayLine Function
variable {t : ℕ}

def During (t : ℕ) (x z : Space) :=
  z = ArrayLine.next^[t] x ∨ ∃ p q : ℕ, p+q = t ∧
    ∃ i, z = ArrayLine.next^[q] (KickFront.flip (ArrayLine.next^[p] x) i)

theorem endpoints (x z : Space) (h : KickFront.Can t x z) : During t x z := by
  rcases h with clean | ⟨i,rfl⟩ | ⟨i,rfl⟩
  · exact .inl clean
  · exact .inr ⟨0,t,zero_add _,i,rfl⟩
  · exact .inr ⟨t,0,add_zero _,i,rfl⟩

def Outside (t : ℕ) (i j : ℤ) := j < i - t ∨ i < j

theorem local_inverse (x : Space) (i : ℤ) (t : ℕ) :
    ∀ j, Outside t i j → prev^[t] (KickFront.flip x i) j = prev^[t] x j := by
  induction t with
  | zero =>
    intro j h
    have ne : j ≠ i := by unfold Outside at h; omega
    exact update_of_ne ne _ _
  | succ t ih =>
    intro j h
    rw [iterate_succ_apply',iterate_succ_apply']
    unfold Outside at h
    simp only [prev,ih j (by unfold Outside; omega),ih (j+1) (by unfold Outside; omega)]

theorem block (x z : Space) (h : During t x z) :
    ∃ i, ∀ j, Outside t i j → prev^[t] z j = x j := by
  have restore := (show LeftInverse prev ArrayLine.next from undo).iterate
  rcases h with rfl | ⟨p,q,rfl,i,rfl⟩
  · exact ⟨0,fun j _ => congrFun (restore t x) j⟩
  · refine ⟨i,fun j out => ?_⟩
    have earlier : Outside p i j := by unfold Outside at *; omega
    rw [iterate_add_apply,restore q,local_inverse _ i p _ earlier,restore p]

/-- After the inverse, at most one of these three sites can disagree
with the original. All three samples are determined by a finite window. -/
theorem two_clean (x z : Space) (h : During t x z) (a b c : ℤ)
    (ab : a + t < b) (bc : b + t < c) :
    let y := prev^[t] z
    (y a = x a ∧ y b = x b) ∨ (y a = x a ∧ y c = x c) ∨ (y b = x b ∧ y c = x c) := by
  obtain ⟨i,out⟩ := block x z h
  by_cases ha : Outside t i a
  · by_cases hb : Outside t i b
    · exact .inl ⟨out a ha,out b hb⟩
    · exact .inr (.inl ⟨out a ha,out c (by unfold Outside at *; omega)⟩)
  · exact .inr (.inr ⟨out b (by unfold Outside at *; omega),out c (by unfold Outside at *; omega)⟩)

end DeepThought.KickSpread
