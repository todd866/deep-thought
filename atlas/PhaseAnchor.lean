import PhaseMinimum

namespace DeepThought.PhaseAnchor
open DeepThought.PhaseCube DeepThought.PhaseDensity
noncomputable section
open Classical
variable {α : Type} [Fintype α] {q w : ℕ} {d : ℝ}

def centre (y : Field α q) (s : Finset α) (j : Fin q) :=
  if h : s.Nonempty then s.inf' h (fun i => y i j) else 0

def box (y : Field α q) (d : ℝ) (s : Finset α) : Finset α :=
  Finset.univ.filter fun i => ∀ j, centre y s j ≤ y i j ∧ y i j < centre y s j + 2*d

theorem admissible (y : Field α q) (d : ℝ) (s : Finset α) : inside y d (box y d s) := by
  refine ⟨fun j => centre y s j+d,?_⟩
  intro i hi j
  obtain ⟨u,v⟩ := (Finset.mem_filter.mp hi).2 j
  constructor <;> linarith

theorem anchors (y : Field α q) (t : Finset α) (fit : inside y d t) :
    ∃ s ⊆ t, s.card ≤ q ∧ t ⊆ box y d s := by
  by_cases ht : t.Nonempty
  · obtain ⟨c,g⟩ := fit
    have a (j : Fin q) : ∃ i ∈ t, ∀ k ∈ t, y i j ≤ y k j :=
      Finset.exists_min_image t (fun i => y i j) ht
    choose i hi least using a
    let s := Finset.univ.image i
    have sub : s ⊆ t := by
      intro u hu
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hu
      exact hi j
    refine ⟨s,sub,by simpa using (Finset.card_image_le (s:=Finset.univ) (f:=i)),?_⟩
    intro k hk
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,fun j => ?_⟩
    have ij : i j ∈ s := Finset.mem_image_of_mem _ (Finset.mem_univ j)
    have ne : s.Nonempty := ⟨_,ij⟩
    have eq : centre y s j = y (i j) j := by
      rw [centre,dite_eq_left ne]
      apply le_antisymm
      · exact Finset.inf'_le _ ij
      · exact Finset.le_inf' _ _ (fun u hu => least j u (sub hu))
    rw [eq]
    exact ⟨least j k hk,by linarith [(g k hk j).2,(g (i j) (hi j) j).1]⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp ht]
    exact ⟨∅,by simp⟩

def extensions (y : Field α q) (d : ℝ) (s : Finset α) :=
  if s ⊆ box y d s then ((box y d s) \ s).powerset.image (fun u => s ∪ u) else ∅

theorem extCount (y : Field α q) (h : ∀ t, inside y d t → t.card ≤ w) (s : Finset α) :
    (extensions y d s).card ≤ 2^(w-s.card) := by
  unfold extensions
  split
  · rename_i hs
    apply le_trans Finset.card_image_le
    rw [Finset.card_powerset,Finset.card_sdiff_of_subset hs]
    exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right (h _ (admissible y d s)) _)
  · simp

def bound (n q w : ℕ) := ∑ j ∈ Finset.range (q+1), n.choose j * 2^(w-j)

theorem count (y : Field α q) (h : ∀ t, inside y d t → t.card ≤ w) :
    Nat.card (Mask y d) ≤ bound (Fintype.card α) q w := by
  let support (p : Mask y d) := Finset.univ.filter (fun i => p.val i = true)
  have inj : Function.Injective support := by
    intro p r e
    apply Subtype.ext
    funext i
    rw [Bool.eq_iff_iff]
    simpa [support] using (show i ∈ support p ↔ i ∈ support r by rw [e])
  let layer (j : ℕ) := (Finset.univ.powersetCard j).biUnion (extensions y d)
  have cover : Finset.univ.image support ⊆ (Finset.range (q+1)).biUnion layer := by
    intro t ht
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨c,g⟩ := p.property
    have fit : inside y d (support p) :=
      ⟨c,fun i hi => g i (Finset.mem_filter.mp hi).2⟩
    obtain ⟨s,sub,le,b⟩ := anchors y _ fit
    refine Finset.mem_biUnion.mpr ⟨s.card,Finset.mem_range.mpr (by omega),?_⟩
    refine Finset.mem_biUnion.mpr ⟨s,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,rfl⟩,?_⟩
    rw [extensions,ite_eq_left (sub.trans b)]
    refine Finset.mem_image.mpr ⟨support p \ s,Finset.mem_powerset.mpr ?_,?_⟩
    · exact Finset.sdiff_subset_sdiff b (by rfl)
    · exact Finset.union_sdiff_of_subset sub
  rw [Nat.card_eq_fintype_card,← Finset.card_univ,← Finset.card_image_of_injective _ inj]
  apply le_trans (Finset.card_le_card cover)
  apply le_trans Finset.card_biUnion_le
  apply Finset.sum_le_sum
  intro j _
  apply le_trans Finset.card_biUnion_le
  calc
    _ ≤ ∑ _s ∈ (Finset.univ : Finset α).powersetCard j, 2^(w-j) := by
      apply Finset.sum_le_sum
      intro s hs
      simpa only [(Finset.mem_powersetCard.mp hs).2] using extCount y h s
    _ = _ := by simp [Finset.card_powersetCard]

theorem record (y z : Field α q) (hd : 0 < d) {k : ℕ} (h : stores y d k)
    (full : Fintype.card α + 1 = 2^k) (move : ∀ i j, |z i j-y i j| ≤ d) :
    Nat.card (Mask z d) ≤ bound (Fintype.card α) q (2^q) :=
  count z (DeepThought.PhaseMinimum.width y z hd h full move)

set_option exponentiation.threshold 2048 in
set_option maxHeartbeats 1800000 in
theorem arithmetic : 2^574 < bound 1023 9 512 ∧ bound 1023 9 512 ≤ 2^575 := by
  norm_num [bound,Finset.sum_range_succ,Nat.choose_eq_descFactorial_div_factorial,
    Nat.descFactorial,Nat.factorial]

theorem nine (y z : Field α 9) (hd : 0 < d) (h : stores y d 10)
    (labels : Fintype.card α = 1023) (move : ∀ i j, |z i j-y i j| ≤ d) :
    stores z d 575 := by
  rw [capacity]
  apply le_trans (record y z hd h (by rw [labels]; decide) move)
  rw [labels]
  exact arithmetic.2

end
end DeepThought.PhaseAnchor
