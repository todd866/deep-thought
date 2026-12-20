import PhaseGraph

namespace DeepThought.PhaseCensus
open DeepThought.PhaseDensity DeepThought.PhaseGraph DeepThought.PhaseSphere
noncomputable section
variable {q : ℕ} {d : ℝ}

abbrev Base := Fin 5
abbrev Node (q : ℕ) := Base ⊕ Pole q

def base (star : Bool) (i j : Base) : Prop :=
  i = j ∨ if star then i = 4 ∨ j = 4 else i < 4 ∧ j < 4 ∧ (i < 2 ↔ 2 ≤ j)

def adj (star : Bool) : Node q → Node q → Prop
  | .inl i, .inl j => base star i j
  | .inr i, .inr j => i.1 = j.1 → i.2 = j.2
  | _, _ => True

theorem refl (b : Bool) (i : Node q) : adj b i i := by
  cases i <;> simp [adj,base]

theorem parts (b : Bool) (s : Finset (Node q)) :
    clique (adj b) s ↔ clique (base b) s.toLeft ∧ legal s.toRight := by
  constructor
  · intro h
    constructor
    · intro i a j c
      exact h _ (Finset.mem_toLeft.mp a) _ (Finset.mem_toLeft.mp c)
    · intro i a c
      have t := h _ (Finset.mem_toRight.mp a) _ (Finset.mem_toRight.mp c)
      simp [adj] at t
  · rintro ⟨h,g⟩ (i|⟨i,u⟩) a (j|⟨j,v⟩) c
    · exact h i (Finset.mem_toLeft.mpr a) j (Finset.mem_toLeft.mpr c)
    · trivial
    · trivial
    · change i = j → u = v
      rintro rfl
      cases u <;> cases v
      · rfl
      · exact (g _ (Finset.mem_toRight.mpr a) (Finset.mem_toRight.mpr c)).elim
      · exact (g _ (Finset.mem_toRight.mpr c) (Finset.mem_toRight.mpr a)).elim
      · rfl

def flip : Equiv.Perm (Finset Base) :=
  (Equiv.swap {0,2} {0,4}).trans ((Equiv.swap {0,3} {1,4}).trans
    ((Equiv.swap {1,2} {2,4}).trans (Equiv.swap {1,3} {3,4})))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem checked : ∀ s : Finset Base, (flip s).card = s.card ∧
    (clique (base false) s ↔ clique (base true) (flip s)) := by
  unfold clique base
  simp only [Bool.false_eq_true,ite_false,ite_true]
  decide

def exchange (q : ℕ) : Equiv.Perm (Finset (Node q)) :=
  Finset.sumEquiv.toEquiv.trans ((flip.prodCongr (Equiv.refl _)).trans
    Finset.sumEquiv.toEquiv.symm)

theorem change (s : Finset (Node q)) :
    exchange q s = (flip s.toLeft).disjSum s.toRight := by rfl

theorem preserve (s : Finset (Node q)) : (exchange q s).card = s.card := by
  have e : s.toLeft.disjSum s.toRight = s := by
    ext x
    cases x <;> simp
  rw [change,Finset.card_disjSum,(checked _).1,← Finset.card_disjSum,e]

theorem allScales (hd : 0 < d) (s : Finset (Node q)) :
    inside (graph (adj false)) d s ↔ inside (graph (adj true)) d (exchange q s) := by
  by_cases h : d ≤ 1/2
  · rw [small _ hd h,small _ hd h,preserve]
  by_cases u : d ≤ 1
  · rw [middle _ (refl _) (by linarith) u,middle _ (refl _) (by linarith) u,
      parts,parts,change,Finset.toLeft_disjSum,Finset.toRight_disjSum,(checked _).2]
  exact iff_of_true (large _ (by linarith) _) (large _ (by linarith) _)

end
end DeepThought.PhaseCensus
