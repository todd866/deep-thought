import PhasePulse

namespace DeepThought.PhaseBreath
open DeepThought.PhaseGraph DeepThought.PhaseCube DeepThought.PhaseDensity
noncomputable section
open Classical
variable {V : Type} [Fintype V] {d : ℝ}

def cloud (a : ℝ) (R : V → V → Prop) : Field V (Fintype.card V) :=
  fun i j => let u := (Fintype.equivFin V).symm j
             if i = u then 1 else if R i u then 0 else -a

variable {a : ℝ}

theorem small (ha : 0 ≤ a) (R : V → V → Prop) (hd : 0 < d) (hi : d ≤ 1/2) (s : Finset V) :
    inside (cloud a R) d s ↔ s.card ≤ 1 := by
  rw [Finset.card_le_one]
  constructor
  · rintro ⟨c,h⟩ i ai j b
    by_contra e
    let k := (Fintype.equivFin V) i
    have x := (h i ai k).2
    have y := (h j b k).1
    simp [cloud,k,Ne.symm e] at x y
    split at y <;> linarith
  · intro h
    by_cases e : s.Nonempty
    · obtain ⟨i,ai⟩ := e
      refine ⟨cloud a R i,?_⟩
      intro j b k
      rw [h j b i ai,sub_self]
      exact ⟨by linarith,hd⟩
    · refine ⟨fun _ => 0,?_⟩
      intro i a; exact (e ⟨i,a⟩).elim

theorem middle (_ha : 0 ≤ a) (hb : a ≤ 1) (R : V → V → Prop) (refl : ∀ i, R i i)
    (lo : 1/2 < d) (hi : 2*d ≤ 1+a) (s : Finset V) :
    inside (cloud a R) d s ↔ clique R s := by
  constructor
  · rintro ⟨c,h⟩ i ai j b
    by_contra e
    have ne : i ≠ j := by rintro rfl; exact e (refl i)
    let k := (Fintype.equivFin V) j
    have x := (h i ai k).1
    have y := (h j b k).2
    simp [cloud,k,ne,e] at x y
    linarith
  · intro h
    refine ⟨fun j => if (Fintype.equivFin V).symm j ∈ s then 1/2 else -a/2,?_⟩
    intro i ai j
    let u := (Fintype.equivFin V).symm j
    change -d ≤ (if i = u then (1:ℝ) else if R i u then 0 else -a) -
      (if u ∈ s then 1/2 else -a/2) ∧ _
    by_cases b : u ∈ s
    · simp only [cloud,show (Fintype.equivFin V).symm j = u by rfl,ite_eq_left b,
        ite_eq_left (h i ai u b)]
      split <;> constructor <;> linarith
    · have ne : i ≠ u := by rintro rfl; contradiction
      simp only [cloud,show (Fintype.equivFin V).symm j = u by rfl,ite_eq_right b,ite_eq_right ne]
      split <;> constructor <;> linarith

theorem large (ha : 0 ≤ a) (_hb : a ≤ 1) (R : V → V → Prop) (lo : 1+a < 2*d) (s : Finset V) :
    inside (cloud a R) d s := by
  refine ⟨fun _ => (1-a)/2,?_⟩
  intro i _ j
  simp only [cloud]
  split_ifs <;> constructor <;> linarith

end
end DeepThought.PhaseBreath
