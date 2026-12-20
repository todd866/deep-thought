import PhaseSphere

namespace DeepThought.PhaseGraph
open DeepThought.PhaseCube DeepThought.PhaseDensity
noncomputable section
open Classical
variable {V : Type} [Fintype V] {d : ℝ}

def graph (R : V → V → Prop) : Field V (Fintype.card V) :=
  fun i j => let u := (Fintype.equivFin V).symm j
             if i = u then 1 else if R i u then 0 else -1

def clique (R : V → V → Prop) (s : Finset V) := ∀ i ∈ s, ∀ j ∈ s, R i j

theorem small (R : V → V → Prop) (hd : 0 < d) (hi : d ≤ 1/2) (s : Finset V) :
    inside (graph R) d s ↔ s.card ≤ 1 := by
  rw [Finset.card_le_one]
  constructor
  · rintro ⟨c,h⟩ i a j b
    by_contra e
    let k := (Fintype.equivFin V) i
    have x := (h i a k).2
    have y := (h j b k).1
    simp [graph,k,Ne.symm e] at x y
    split at y <;> linarith
  · intro h
    by_cases e : s.Nonempty
    · obtain ⟨i,a⟩ := e
      refine ⟨graph R i,?_⟩
      intro j b k
      rw [h j b i a,sub_self]
      exact ⟨by linarith,hd⟩
    · refine ⟨fun _ => 0,?_⟩
      intro i a; exact (e ⟨i,a⟩).elim

theorem middle (R : V → V → Prop) (refl : ∀ i, R i i)
    (lo : 1/2 < d) (hi : d ≤ 1) (s : Finset V) :
    inside (graph R) d s ↔ clique R s := by
  constructor
  · rintro ⟨c,h⟩ i a j b
    by_contra e
    have ne : i ≠ j := by rintro rfl; exact e (refl i)
    let k := (Fintype.equivFin V) j
    have x := (h i a k).1
    have y := (h j b k).2
    simp [graph,k,ne,e] at x y
    linarith
  · intro h
    refine ⟨fun j => if (Fintype.equivFin V).symm j ∈ s then 1/2 else -1/2,?_⟩
    intro i a j
    let u := (Fintype.equivFin V).symm j
    change -d ≤ (if i = u then (1:ℝ) else if R i u then 0 else -1) -
      (if u ∈ s then 1/2 else -1/2) ∧ _
    by_cases b : u ∈ s
    · simp only [graph,show (Fintype.equivFin V).symm j = u by rfl,ite_eq_left b,
        ite_eq_left (h i a u b)]
      split <;> constructor <;> linarith
    · have ne : i ≠ u := by rintro rfl; contradiction
      simp only [graph,show (Fintype.equivFin V).symm j = u by rfl,ite_eq_right b,ite_eq_right ne]
      split <;> constructor <;> linarith

theorem large (R : V → V → Prop) (lo : 1 < d) (s : Finset V) :
    inside (graph R) d s := by
  refine ⟨fun _ => 0,?_⟩
  intro i _ j
  simp only [graph]
  split_ifs <;> constructor <;> linarith

end
end DeepThought.PhaseGraph
