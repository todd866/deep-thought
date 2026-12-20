import PhaseLocalHole

namespace DeepThought.PhasePath
open DeepThought.PhaseDensity DeepThought.PhaseGraph DeepThought.PhaseLocal
open DeepThought.PhaseLocalHole DeepThought.PhaseChain
noncomputable section
variable {q : ℕ} {d : ℝ}

theorem forced (s : Finset (Node q)) (h : clique (adj true) s) (sz : s.card = q+2)
    (i : Base) (hi : Sum.inl i ∈ s) (least : ∀ j ∈ s.toLeft, i ≤ j) :
    ∃ j ∈ s.toLeft, j.val = i.val+1 := by
  have a := twoLeft s h sz
  have e : ∃ j ∈ s.toLeft, j ≠ i := by
    by_contra! g
    have small : s.toLeft.card ≤ 1 := Finset.card_le_one.mpr
      (fun u hu v hv => (g u hu).trans (g v hv).symm)
    omega
  obtain ⟨j,hj,ne⟩ := e
  have x : base true i j := h _ hi _ (Finset.mem_toLeft.mp hj)
  simp [base,Ne.symm ne] at x
  have le : i.val ≤ j.val := least j hj
  rcases x with x|x
  · exact ⟨j,hj,x.symm⟩
  · exact (Nat.not_succ_le_self _ (x.le.trans le)).elim

theorem vanishes (lo : 1/2 < d) (hi : d ≤ 1) (c : Chain (Node q))
    (sz : pureSize (q+2) c) (h : supported (inside (graph (adj true)) d) c)
    (z : boundary c = 0) : c = 0 := by
  classical
  have ok (s : Finset (Node q)) (e : c s ≠ 0) :=
    (middle _ (PhaseLocal.refl _) lo hi _).mp (h _ e)
  let used := Finset.univ.filter (fun i : Base =>
    ∃ s, c s ≠ 0 ∧ Sum.inl i ∈ s)
  by_contra nonzero
  have ne : used.Nonempty := by
    obtain ⟨s,hs⟩ := Function.ne_iff.mp nonzero
    change c s ≠ 0 at hs
    have a := twoLeft s (ok s hs) (sz s hs)
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0 < s.toLeft.card)
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,s,hs,Finset.mem_toLeft.mp hi⟩⟩
  let i := used.min' ne
  obtain ⟨s,hs,is⟩ := (Finset.mem_filter.mp (used.min'_mem ne)).2
  have nextV (u : Finset (Node q)) (hu : c u ≠ 0) (iu : Sum.inl i ∈ u) :=
    forced u (ok u hu) (sz u hu) i iu (fun j hj =>
      Finset.min'_le used j (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,u,hu,Finset.mem_toLeft.mp hj⟩))
  obtain ⟨j,hj,eq⟩ := nextV s hs is
  have ij : i ≠ j := ne_of_lt (show i.val < j.val from eq.ge)
  have js : Sum.inl j ∈ s := Finset.mem_toLeft.mp hj
  let t := s.erase (Sum.inl j)
  have it : Sum.inl i ∈ t := Finset.mem_erase.mpr
    ⟨fun e => ij (Sum.inl.inj e),is⟩
  have jt : Sum.inl j ∉ t := Finset.notMem_erase _ _
  have value : boundary c t = c s := by
    rw [boundary,Finset.sum_eq_single (Sum.inl j)]
    · rw [term,ite_eq_right jt,show insert (Sum.inl j) t = s from Finset.insert_erase js]
    · intro v _ vj
      unfold term
      split
      · rfl
      · by_contra u
        obtain ⟨k,hk,ek⟩ := nextV _ u (Finset.mem_insert_of_mem it)
        have kj : k = j := Fin.ext (ek.trans eq.symm)
        subst k
        exact jt ((Finset.mem_insert.mp (Finset.mem_toLeft.mp hk)).resolve_left (Ne.symm vj))
    · simp
  rw [z] at value
  exact hs value.symm

def hasHole {V : Type} [Fintype V] [DecidableEq V] (P : Finset V → Prop) (r : ℕ) :=
  ∃ c : Chain V, pureSize (r+1) c ∧ supported P c ∧ boundary c = 0 ∧
    ¬ ∃ b, supported P b ∧ boundary b = c

theorem contrast (q : ℕ) :
    ∃ y z : DeepThought.PhaseCube.Field (Node q) (Fintype.card (Node q)),
      (∀ v : Node q, ∃ f : Equiv.Perm (Finset (Node q)), ∀ s,
        (v ∈ f s ↔ v ∈ s) ∧ (f s).card = s.card ∧ (f s).toRight = s.toRight ∧
        ∀ r : ℝ, 0 < r → (inside y r s ↔ inside z r (f s))) ∧
      (∀ r : ℝ, 1/2 < r → r ≤ 1 →
        hasHole (inside y r) (q+1) ∧ ¬ hasHole (inside z r) (q+1)) := by
  refine ⟨graph (adj false),graph (adj true),?_,?_⟩
  · intro v
    refine ⟨exchange q (pick v),fun s => ⟨marked v s,preserve _ s,?_,fun _ h => allScales _ h s⟩⟩
    rw [change,Finset.toRight_disjSum]
  · intro r lo hi
    refine ⟨⟨cycle q,degree q,supportedJoin lo hi q,closedJoin q,unfilled lo hi q⟩,?_⟩
    rintro ⟨c,sz,h,z,no⟩
    rw [vanishes lo hi c sz h z] at no
    exact no ⟨0,by intro u hu; contradiction,by funext t; simp [boundary,term]⟩

end
end DeepThought.PhasePath
