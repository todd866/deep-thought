import LockRoving

/-! Compare a bound on all channels ever touched with a bound at each
instant. Terminal ambiguity for the former is an exact Hamming test
after partition by the protected coordinates. -/
namespace DeepThought.LockFixed
open LockRoving LockBudget Finset
noncomputable section

variable {n s : ℕ} {g : Fin n → ℝ} {ε : ℝ} {b c : Word n}

def Fixed (g : Fin n → ℝ) (s : ℕ) (x : Paths n) :=
  ∃ A : Finset (Fin n), A.card ≤ s ∧ ∀ i t, 0 ≤ t → Live g x i t → i ∈ A

def differences (b c : Word n) := univ.filter fun i => b i ≠ c i

theorem untouched {x : Paths n} (law : Run g ε b x) (i : Fin n)
    (quiet : ∀ t, 0 ≤ t → ¬ Live g x i t) : Prepared (g i) 0 (b i) (x i) := by
  refine ⟨fun t ht => ?_,(law i).2⟩
  obtain ⟨v,hv,_⟩ := (law i).1 t ht
  have e := quiet t ht
  unfold Live at e
  rw [hv.deriv,not_not] at e
  exact ⟨v,hv,by rw [e,abs_zero]⟩

theorem cost (hg : ∀ i, 0 ≤ g i) (h : Meet g ε (Fixed g s) b c) :
    (differences b c).card ≤ 2*s := by
  obtain ⟨T,ht,x,y,hx,hy,⟨A,a,la⟩,⟨D,d,ld⟩,eq⟩ := h
  have sub : differences b c ⊆ A ∪ D := by
    intro i hi
    by_contra bad
    rw [mem_union,not_or] at bad
    have p := untouched hx i (fun t t0 q => bad.1 (la i t t0 q))
    have r := untouched hy i (fun t t0 q => bad.2 (ld i t t0 q))
    apply (mem_filter.mp hi).2
    rw [← recover (hg i) (hg i) p ht,← recover (hg i) (hg i) r ht,eq i]
  rw [two_mul]
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add a d))

theorem sharp (hg : ∀ i, 0 ≤ g i) (he : 0 ≤ ε) :
    Meet g ε (Fixed g s) b c ↔
      (∀ i, ε ≤ g i → b i = c i) ∧ (differences b c).card ≤ 2*s := by
  refine ⟨fun h => ⟨agrees hg h,cost hg h⟩,?_⟩
  rintro ⟨same,small⟩
  let D := differences b c
  obtain ⟨A,sub,size⟩ := exists_subset_card_eq (min_le_right s D.card)
  let w : Word n := fun i => if i ∈ A then c i else b i
  have common (i : Fin n) (h : ε ≤ g i) : b i = w i ∧ c i = w i := by
    simp [w,same i h]
  obtain ⟨L,pos,room⟩ := LockRoving.room g ε
  obtain ⟨u,_,left,e⟩ := arrange (b := b) (c := w) hg he pos room
    (fun i bad => lt_of_not_ge (fun h => bad (common i h).1))
  obtain ⟨v,_,right,f⟩ := arrange (b := c) (c := w) hg he pos room
    (fun i bad => lt_of_not_ge (fun h => bad (common i h).2))
  refine ⟨n*L,by positivity,_,_,u,v,⟨A,?_,?_⟩,⟨D \ A,?_,?_⟩,fun i => (e i).trans (f i).symm⟩
  · exact size.le.trans (min_le_left _ _)
  · intro i t _ hit
    by_contra a
    exact left i t hit (by simp [w,a])
  · rw [card_sdiff_of_subset sub,size]
    change D.card ≤ 2*s at small
    omega
  · intro i t _ hit
    have k := right i t hit
    have a : i ∉ A := by intro h; exact k (by simp [w,h])
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,fun eq => k (by simp [w,a,eq])⟩,a⟩

theorem repetition (hg : ∀ i, 0 ≤ g i) (he : 0 ≤ ε) (weak : ∀ i, g i < ε) (s : ℕ) :
    Meet g ε (Serial g) (fun _ => false) (fun _ => true) ∧
    (Meet g ε (Fixed g s) (fun _ => false) (fun _ => true) ↔ n ≤ 2*s) := by
  have e : ∀ i, ε ≤ g i → false = true := fun i h => ((weak i).not_ge h).elim
  rw [LockRoving.sharp hg he,sharp hg he]
  exact ⟨e,by rw [and_iff_right e]; simp [differences]⟩

end
end DeepThought.LockFixed
