import KickCode

/-! At three ticks, adjacent triplication admits an exact collision
of two different messages. Each run has a single physical flip. -/
namespace DeepThought.KickAdjacent
open ArrayLine ArrayIntegral KickSpread

def blank : Space := fun _ => (false,false)
def stripe : Space := fun j => (decide (0 ≤ j ∧ j < 3),decide (j = 1))
def firstOnly : Bits := fun k => decide (k = 0)
def Adjacent (x : Space) (u : Bits) :=
  ∀ k r : ℕ, r < 3 → (x (↑(3*k+r) : ℤ)).1 = u k

theorem encoded : Adjacent blank (fun _ => false) ∧ Adjacent stripe firstOnly := by
  refine ⟨fun _ _ _ => rfl,fun k r hr => ?_⟩
  change decide (0 ≤ (↑(3*k+r) : ℤ) ∧ (↑(3*k+r) : ℤ) < 3) = decide (k = 0)
  by_cases h : k = 0
  · rw [decide_eq_true (by omega),decide_eq_true h]
  · rw [decide_eq_false (by omega),decide_eq_false h]

theorem quiet : ArrayLine.next blank = blank := rfl

theorem one : KickFront.flip (ArrayLine.next stripe) 3 =
    (fun j : ℤ => (decide (j = 1),decide (j = 1))) := by
  funext j
  by_cases hit : j = 3
  · subst j
    simp [KickFront.flip,ArrayLine.next,stripe]
  rw [KickFront.flip,Function.update_of_ne hit]
  by_cases first : j = 1
  · subst j
    decide
  by_cases second : j = 2
  · subst j
    decide
  simp [ArrayLine.next,stripe,first,show j-1 ≠ 1 by omega]
  omega

theorem collision :
    ArrayLine.next^[2] (KickFront.flip (ArrayLine.next stripe) 3) =
      KickFront.flip (ArrayLine.next^[3] blank) 2 := by
  rw [one]
  have h : ArrayLine.next^[3] blank = blank := by simp [Function.iterate_succ_apply',quiet]
  rw [h]
  funext j
  by_cases hit : j = 2
  · subst j
    simp [KickFront.flip,blank,Function.iterate_succ_apply',ArrayLine.next]
  rw [KickFront.flip,Function.update_of_ne hit]
  simp [blank,Function.iterate_succ_apply',ArrayLine.next,show j-1 ≠ 1 by omega]

theorem shared (k : ℕ) : ∃ z, During (3+k) blank z ∧ During (3+k) stripe z := by
  refine ⟨ArrayLine.next^[k] (KickFront.flip (ArrayLine.next^[3] blank) 2),
    .inr ⟨3,k,rfl,2,rfl⟩,.inr ⟨1,k+2,by omega,3,?_⟩⟩
  rw [Function.iterate_add_apply,Function.iterate_one,collision]

theorem impossible (k : ℕ) :
    ¬ ∃ judge : Space → Bits, ∀ x u z, Adjacent x u → During (3+k) x z → judge z = u := by
  rintro ⟨judge,ok⟩
  obtain ⟨z,a,b⟩ := shared k
  have bad : false = true :=
    congrFun ((ok _ _ _ encoded.1 a).symm.trans (ok _ _ _ encoded.2 b)) 0
  contradiction

end DeepThought.KickAdjacent
