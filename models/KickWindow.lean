import KickFront

/-! Every endpoint component meets every cylinder of finite observations,
for every positive separation of the two possible disturbance times. -/
namespace DeepThought.KickWindow
open Function ArrayLine KickFront Finset

theorem extend {s : Finset ℤ} {i : ℤ} {P : ℤ → Prop}
    (h : P i ∧ ∀ j ∈ s, P j) : ∀ j ∈ insert i s, P j := by
  intro j hj
  rcases mem_insert.mp hj with rfl | hj
  · exact h.1
  · exact h.2 j hj

theorem first (t : ℕ) (x y : Space) (s : Finset ℤ) :
    ∃ w, Linked (t+1) (ArrayLine.next^[t+1] x) (ArrayLine.next^[t+1] w) ∧
      ∀ j ∈ s, (ArrayLine.next^[t+1] w j).1 = (y j).1 := by
  induction s using Finset.induction_on_min with
  | empty => exact ⟨x,.refl,by simp⟩
  | insert j s lt ih =>
    obtain ⟨w,path,ok⟩ := ih
    by_cases same : (ArrayLine.next^[t+1] w j).1 = (y j).1
    · exact ⟨w,path,extend ⟨same,ok⟩⟩
    obtain ⟨hit,after⟩ := target w j t
    refine ⟨KickFront.flip w (j-t),path.tail (pre _ _ _),extend ⟨?_,?_⟩⟩
    · exact hit.symm.trans (Bool.not_eq.mpr same)
    · intro k hk
      exact (after k (lt k hk)).symm.trans (ok k hk)

theorem second (t : ℕ) (x y : Space) (s : Finset ℤ) :
    ∃ z, Linked t x z ∧ (∀ j, (z j).1 = (x j).1) ∧ ∀ j ∈ s, (z j).2 = (y j).2 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨x,.refl,fun _ => rfl,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨z,path,same,ok⟩ := ih
    by_cases eq : (z i).2 = (y i).2
    · exact ⟨z,path,same,extend ⟨eq,ok⟩⟩
    refine ⟨KickFront.flip z i,path.tail (post _ _ _),?_,extend ⟨?_,?_⟩⟩
    · intro j
      by_cases e : j = i
      · subst j
        simpa [KickFront.flip] using same i
      · simpa [KickFront.flip,e] using same j
    · simpa [KickFront.flip] using Bool.not_eq.mpr eq
    · intro j hj
      have ne : j ≠ i := by rintro rfl; contradiction
      simpa [KickFront.flip,ne] using ok j hj

theorem patch (t : ℕ) (x y : Space) (s : Finset ℤ) :
    ∃ z, Linked (t+1) x z ∧ ∀ j ∈ s, z j = y j := by
  have onto := (show LeftInverse ArrayLine.next prev from redo).iterate (t+1) x
  obtain ⟨w,h,a⟩ := first t (prev^[t+1] x) y s
  rw [onto] at h
  obtain ⟨z,g,b,c⟩ := second (t+1) (ArrayLine.next^[t+1] w) y s
  exact ⟨z,h.trans g,fun j hj => Prod.ext ((b j).trans (a j hj)) (c j hj)⟩

end DeepThought.KickWindow
