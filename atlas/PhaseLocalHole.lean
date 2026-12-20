import PhaseLocal

namespace DeepThought.PhaseLocalHole
open DeepThought.PhaseDensity DeepThought.PhaseGraph DeepThought.PhaseSphere
open DeepThought.PhaseLocal DeepThought.PhaseChain
noncomputable section
variable {q : ℕ} {d : ℝ}

def loop : Chain Base := fun s =>
  if s = {1,2} ∨ s = {1,4} ∨ s = {2,3} ∨ s = {3,4} then 1 else 0

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checkLoop : ∀ s : Finset Base, boundary loop s = 0 ∧
    (loop s ≠ 0 → clique (base false) s ∧ s.card = 2) ∧
    (clique (base false) s → s.card ≤ 2) := by
  unfold clique base
  simp only [Bool.false_eq_true,ite_false]
  decide

def cycle (q : ℕ) : Chain (Node q) := fun s => loop s.toLeft * shell q s.toRight

theorem closedJoin (q : ℕ) : boundary (cycle q) = 0 := by
  funext s
  have l (i : Base) : term (cycle q) s (.inl i) = term loop s.toLeft i * shell q s.toRight := by
    by_cases h : Sum.inl i ∈ s <;> simp [term,cycle,h]
  have r (i : Pole q) : term (cycle q) s (.inr i) = loop s.toLeft * term (shell q) s.toRight i := by
    by_cases h : Sum.inr i ∈ s <;> simp [term,cycle,h]
  rw [boundary,Fintype.sum_sum_type]
  simp only [l,r,← Finset.sum_mul,← Finset.mul_sum]
  change boundary loop s.toLeft * shell q s.toRight +
    loop s.toLeft * boundary (shell q) s.toRight = 0
  rw [(checkLoop _).1,closed]
  simp

theorem degree (q : ℕ) : pureSize (q+2) (cycle q) := by
  intro s h
  have u := (checkLoop s.toLeft).2.1 (left_ne_zero_of_mul h)
  have v := cycleSize q s.toRight (right_ne_zero_of_mul h)
  have e : s.toLeft.disjSum s.toRight = s := by ext x; cases x <;> simp
  rw [← e,Finset.card_disjSum,u.2,v,add_comm]

theorem supportedJoin (lo : 1/2 < d) (hi : d ≤ 1) (q : ℕ) :
    supported (inside (graph (adj false)) d) (cycle q) := by
  intro s h
  rw [middle _ (PhaseLocal.refl _) lo hi,parts]
  exact ⟨((checkLoop _).2.1 (left_ne_zero_of_mul h)).1,
    (before hi (by linarith) _).mp (carried hi (by linarith) q _ (right_ne_zero_of_mul h))⟩

theorem poles (s : Finset (Node q)) (r : legal s.toRight) : s.toRight.card ≤ q := by
  have inj : Set.InjOn Prod.fst (s.toRight : Set (Pole q)) := by
    rintro ⟨i,u⟩ a ⟨j,v⟩ b e
    change i = j at e
    subst j
    cases u <;> cases v
    · rfl
    · exact (r i a b).elim
    · exact (r i b a).elim
    · rfl
  have bound := Finset.card_le_univ (s.toRight.image Prod.fst)
  rw [Finset.card_image_of_injOn inj,Fintype.card_fin] at bound
  exact bound

theorem maxSize (s : Finset (Node q)) (h : clique (adj false) s) : s.card ≤ q+2 := by
  obtain ⟨l,r⟩ := (parts _ _).mp h
  have bound := poles s r
  have e : s.toLeft.disjSum s.toRight = s := by ext x; cases x <;> simp
  have u := (checkLoop _).2.2 l
  rw [← e,Finset.card_disjSum]
  omega

theorem unfilled (lo : 1/2 < d) (hi : d ≤ 1) (q : ℕ) :
    ¬ ∃ c, supported (inside (graph (adj false)) d) c ∧ boundary c = cycle q := by
  rintro ⟨c,h,e⟩
  let r := Finset.univ.image (fun i : Fin q => (i,false))
  let s : Finset (Node q) := ({1,2} : Finset Base).disjSum r
  have ok : legal r := by simp [legal,r]
  have sz : r.card = q := by
    unfold r
    rw [Finset.card_image_of_injective _ (by intro i j h; simpa using h)]
    simp
  have t : cycle q s ≠ 0 := by simp [cycle,s,loop,shell,ok,sz]
  have z : boundary c s = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    unfold term
    split
    · rfl
    · rename_i a
      by_contra ne
      have m := maxSize _ ((middle _ (PhaseLocal.refl _) lo hi _).mp (h _ ne))
      rw [Finset.card_insert_of_notMem a,degree q _ t] at m
      omega
  exact t (e ▸ z)

theorem twoLeft (s : Finset (Node q)) (h : clique (adj true) s) (sz : s.card = q+2) :
    2 ≤ s.toLeft.card := by
  have b := poles s ((parts _ _).mp h).2
  have e : s.toLeft.disjSum s.toRight = s := by ext x; cases x <;> simp
  rw [← e,Finset.card_disjSum] at sz
  omega

end
end DeepThought.PhaseLocalHole
