import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith

/-! Complete data force one global choice of symmetry.
Two separated anchors give a quantitative version. -/
namespace DeepThought.SquareFullReadout

variable {V A B : Type}

theorem global_choice (a : V → A) (b : V → B)
    (h : ∀ i j, a i = a j ∨ b i = b j) :
    (∀ i j, a i = a j) ∨ (∀ i j, b i = b j) := by
  by_cases e : ∀ i j, a i = a j
  · exact Or.inl e
  right
  push Not at e
  obtain ⟨p,q,ne⟩ := e
  have same := (h p q).resolve_left ne
  have one (i : V) : b i = b p := by
    rcases h i p with u|v
    · exact ((h i q).resolve_left (fun z => ne (u.symm.trans z))).trans same.symm
    · exact v
  exact fun i j => (one i).trans (one j).symm

theorem anchors (d : V → V → ℝ) (v : V → ℝ) (p q : V)
    (triangle : ∀ i, d p q ≤ d i p + d i q)
    {gap err : ℝ} (sep : 2*gap ≤ d p q) (pos : 0 < gap)
    (bound : ∀ i j, gap ≤ d i j → |v i - v j| ≤ err) :
    ∀ i j, |v i - v j| ≤ 3*err := by
  have pq := abs_le.mp (bound p q (by linarith))
  have near (i : V) : v p - err ≤ v i ∧ v i ≤ v p + err ∨
      v q - err ≤ v i ∧ v i ≤ v q + err := by
    by_cases h : gap ≤ d i p
    · left
      obtain ⟨l,u⟩ := abs_le.mp (bound i p h)
      constructor <;> linarith
    · right
      obtain ⟨l,u⟩ := abs_le.mp (bound i q (by linarith [triangle i]))
      constructor <;> linarith
  intro i j
  rcases near i with ⟨a,b⟩|⟨a,b⟩ <;> rcases near j with ⟨c,e⟩|⟨c,e⟩ <;>
    apply abs_le.mpr <;> constructor <;> linarith [pq.1,pq.2]

end DeepThought.SquareFullReadout
