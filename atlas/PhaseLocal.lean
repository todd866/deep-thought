import PhaseGraph

namespace DeepThought.PhaseLocal
open DeepThought.PhaseDensity DeepThought.PhaseGraph DeepThought.PhaseSphere
noncomputable section
variable {q : ℕ} {d : ℝ}

abbrev Base := Fin 6
abbrev Node (q : ℕ) := Base ⊕ Pole q

def base (path : Bool) (i j : Base) : Prop :=
  i = j ∨ if path then i.val+1 = j.val ∨ j.val+1 = i.val else
    (i = 0 ∧ j = 5) ∨ (i = 5 ∧ j = 0) ∨
    (i = 1 ∨ i = 3) ∧ (j = 2 ∨ j = 4) ∨ (j = 1 ∨ j = 3) ∧ (i = 2 ∨ i = 4)

def adj (path : Bool) : Node q → Node q → Prop
  | .inl i, .inl j => base path i j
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

def flip (alt : Bool) : Equiv.Perm (Finset Base) :=
  if alt then (Equiv.swap {1,4} {4,5}).trans (Equiv.swap {0,5} {0,1})
  else (Equiv.swap {1,4} {0,1}).trans (Equiv.swap {0,5} {4,5})

def pick : Node q → Bool
  | .inl i => decide (i = 0 ∨ i = 4)
  | .inr _ => false

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : ∀ alt : Bool, ∀ s : Finset Base, (flip alt s).card = s.card ∧
    (clique (base false) s ↔ clique (base true) (flip alt s)) := by
  unfold clique base
  simp only [Bool.false_eq_true,ite_false,ite_true]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem fixed : ∀ i : Base, ∀ s : Finset Base,
    i ∈ flip (decide (i = 0 ∨ i = 4)) s ↔ i ∈ s := by decide

def exchange (q : ℕ) (alt : Bool) : Equiv.Perm (Finset (Node q)) :=
  Finset.sumEquiv.toEquiv.trans (((flip alt).prodCongr (Equiv.refl _)).trans
    Finset.sumEquiv.toEquiv.symm)

theorem change (alt : Bool) (s : Finset (Node q)) :
    exchange q alt s = (flip alt s.toLeft).disjSum s.toRight := by rfl

theorem marked (v : Node q) (s : Finset (Node q)) :
    v ∈ exchange q (pick v) s ↔ v ∈ s := by
  rw [change]
  cases v with
  | inl i => simp only [pick,Finset.inl_mem_disjSum,fixed,Finset.mem_toLeft]
  | inr i => simp

theorem preserve (alt : Bool) (s : Finset (Node q)) : (exchange q alt s).card = s.card := by
  have e : s.toLeft.disjSum s.toRight = s := by
    ext x
    cases x <;> simp
  rw [change,Finset.card_disjSum,(checked _ _).1,← Finset.card_disjSum,e]

theorem allScales (alt : Bool) (hd : 0 < d) (s : Finset (Node q)) :
    inside (graph (adj false)) d s ↔ inside (graph (adj true)) d (exchange q alt s) := by
  by_cases h : d ≤ 1/2
  · rw [small _ hd h,small _ hd h,preserve]
  by_cases u : d ≤ 1
  · rw [middle _ (refl _) (by linarith) u,middle _ (refl _) (by linarith) u,
      parts,parts,change,Finset.toLeft_disjSum,Finset.toRight_disjSum,(checked _ _).2]
  exact iff_of_true (large _ (by linarith) _) (large _ (by linarith) _)

end
end DeepThought.PhaseLocal
