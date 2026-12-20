import FiveRepair
namespace DeepThought.CollectiveGap
open DeepThought.FiveRepair
noncomputable section
variable {α : Type} [DecidableEq α]
abbrev Net (α : Type) := Finset (α × α)
abbrev View (α : Type) := α × α → Bool

def labels (c : Bool) (x : α → Bool) : View α := fun p => code c x p.1 p.2
def defects (E : Net α) (a b : View α) := E.filter (fun e => a e ≠ b e)
def close (E : Net α) (t : ℕ) (a b : View α) := (defects E a b).card ≤ t

theorem overlap (E : Net α) (t : ℕ) (a b : View α) :
    (∃ y, close E t a y ∧ close E t b y) ↔ (defects E a b).card ≤ 2*t := by
  constructor
  · rintro ⟨y,h,k⟩
    have sub : defects E a b ⊆ defects E a y ∪ defects E b y := by
      intro e he
      simp only [defects,Finset.mem_filter,Finset.mem_union] at he ⊢
      by_cases d : a e = y e
      · exact Or.inr ⟨he.1,fun r => he.2 (d.trans r.symm)⟩
      · exact Or.inl ⟨he.1,d⟩
    unfold close at h k
    exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans (by omega))
  · intro h
    have pos : 0 < ((defects E a b).powersetCard (min (defects E a b).card t)).card := by
      rw [Finset.card_powersetCard]
      exact Nat.choose_pos (min_le_left _ _)
    obtain ⟨s,hs⟩ := Finset.card_pos.mp pos
    obtain ⟨sub,size⟩ := Finset.mem_powersetCard.mp hs
    let y : View α := fun e => if e ∈ s then b e else a e
    refine ⟨y,?_,?_⟩
    · have inc : defects E a y ⊆ s := by
        intro e he
        by_contra ne
        exact (Finset.mem_filter.mp he).2 (by simp [y,ne])
      exact (Finset.card_le_card inc).trans (by omega)
    · have inc : defects E b y ⊆ defects E a b \ s := by
        intro e he
        obtain ⟨m,d⟩ := Finset.mem_filter.mp he
        have ne : e ∉ s := fun r => d (by simp [y,r])
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨m,by simpa [y,ne,ne_comm] using d⟩,ne⟩
      apply (Finset.card_le_card inc).trans
      rw [Finset.card_sdiff_of_subset sub]
      omega

def mono (E : Net α) (z : α → Bool) := E.filter (fun e => z e.1 = z e.2)
def cut (E : Net α) (z : α → Bool) := E.filter (fun e => z e.1 ≠ z e.2)

omit [DecidableEq α] in
theorem opposite (E : Net α) (x y : α → Bool) :
    defects E (labels false x) (labels true y) = mono E (fun i => x i ^^ y i) := by
  ext e
  have f : ∀ a b c d : Bool, (false ^^ a ^^ b) ≠ (true ^^ c ^^ d) ↔
      (a ^^ c) = (b ^^ d) := by decide
  simp only [defects,mono,Finset.mem_filter,labels,FiveRepair.code,f]

omit [DecidableEq α] in
theorem withinClass (E : Net α) (x y : α → Bool) (c : Bool) :
    defects E (labels c x) (labels c y) = cut E (fun i => x i ^^ y i) := by
  ext e
  have f : ∀ a b p q d : Bool, (d ^^ a ^^ b) ≠ (d ^^ p ^^ q) ↔
      (a ^^ p) ≠ (b ^^ q) := by decide
  simp only [defects,cut,Finset.mem_filter,labels,FiveRepair.code,f]

def remembers (E : Net α) (t : ℕ) :=
  ∃ read : View α → Bool, ∀ c x y, close E t (labels c x) y → read y = c

theorem exactThreshold (E : Net α) (t : ℕ) :
    remembers E t ↔ ∀ z, 2*t < (mono E z).card := by
  classical
  constructor
  · rintro ⟨read,h⟩ z
    by_contra! low
    have e := (overlap E t (labels false (fun _ => false)) (labels true z)).mpr
      (by simpa [opposite] using low)
    obtain ⟨y,a,b⟩ := e
    exact Bool.false_ne_true ((h _ _ y a).symm.trans (h _ _ y b))
  · intro h
    refine ⟨fun y => decide (∃ x, close E t (labels true x) y), ?_⟩
    intro c x y e
    cases c with
    | true => exact decide_eq_true (show ∃ x, close E t (labels true x) y from ⟨x,e⟩)
    | false =>
      apply decide_eq_false
      rintro ⟨u,d⟩
      have bad := (overlap E t _ _).mp ⟨y,e,d⟩
      rw [opposite] at bad
      exact (h _).not_ge bad

def detail (E : Net α) (t : ℕ) :=
  ∀ c x u y, close E t (labels c x) y → close E t (labels c u) y →
    (defects E (labels c x) (labels c u)).card = 0

theorem detailThreshold (E : Net α) (t : ℕ) :
    detail E t ↔ ∀ z, (cut E z).card = 0 ∨ 2*t < (cut E z).card := by
  constructor
  · intro h z
    by_cases k : 2*t < (cut E z).card
    · exact .inr k
    left
    have p := (overlap E t (labels false (fun _ => false)) (labels false z)).mpr
      (by simpa [withinClass] using le_of_not_gt k)
    obtain ⟨y,a,b⟩ := p
    simpa [withinClass] using h _ _ _ _ a b
  · intro h c x u y a b
    have e := (overlap E t _ _).mp ⟨y,a,b⟩
    rw [withinClass] at e ⊢
    exact (h _).resolve_right (not_lt.mpr e)

def complete [LinearOrder α] (s : Finset α) : Net α :=
  (s ×ˢ s).filter (fun e => e.1 < e.2)

section Ordered
variable {β : Type} [LinearOrder β]

theorem pairCount (s : Finset β) :
    2 * (complete s).card + s.card = s.card * s.card := by
  let rev := (s ×ˢ s).filter (fun e => e.2 < e.1)
  have size : (complete s).card = rev.card := by
    apply Finset.card_bij (fun e _ => e.swap)
    · simp [complete,rev,and_comm]
    · exact fun _ _ _ _ e => Prod.swap_injective e
    · intro e he
      exact ⟨e.swap,by simpa [complete,rev,and_comm] using he,by simp⟩
  have dis : Disjoint (complete s) rev := by
    simp only [Finset.disjoint_left,complete,rev,Finset.mem_filter]
    exact fun _ a b => (not_lt.mpr a.2.le) b.2
  have eq : complete s ∪ rev = s.offDiag := by
    ext p
    simp only [complete,rev,Finset.mem_union,Finset.mem_filter,Finset.mem_product,
      Finset.mem_offDiag,ne_iff_lt_or_gt]
    tauto
  have h := Finset.card_union_of_disjoint dis
  rw [eq,Finset.offDiag_card] at h
  have : s.card ≤ s.card * s.card := Nat.le_mul_self _
  omega

def side (s : Finset β) (z : β → Bool) (b : Bool) := s.filter (fun i => z i = b)

omit [LinearOrder β] in
theorem splitSize (s : Finset β) (z : β → Bool) :
    (side s z false).card + (side s z true).card = s.card := by
  simpa [side] using Finset.card_filter_add_card_filter_not (s := s) (fun i => z i = false)

theorem monoCount (s : Finset β) (z : β → Bool) :
    (mono (complete s) z).card + (side s z false).card * (side s z true).card =
      (complete s).card := by
  have parts : mono (complete s) z =
      complete (side s z false) ∪ complete (side s z true) := by
    ext p
    simp only [mono,complete,side,Finset.mem_filter,Finset.mem_product,Finset.mem_union]
    cases z p.1 <;> cases z p.2 <;> simp
  have dis : Disjoint (complete (side s z false)) (complete (side s z true)) := by
    rw [Finset.disjoint_left]
    intro e h k
    simp only [complete,side,Finset.mem_filter,Finset.mem_product] at h k
    exact Bool.false_ne_true (h.1.1.2.symm.trans k.1.1.2)
  rw [parts,Finset.card_union_of_disjoint dis]
  have a := pairCount s
  rw [← splitSize s z] at a
  nlinarith [pairCount (side s z false),pairCount (side s z true)]

theorem cutCount (s : Finset β) (z : β → Bool) :
    (cut (complete s) z).card = (side s z false).card * (side s z true).card := by
  have a := Finset.card_filter_add_card_filter_not (s := complete s)
    (fun e => z e.1 = z e.2)
  exact Nat.add_left_cancel (a.trans (monoCount s z).symm)

theorem partition (s : Finset β) (k : ℕ) (hk : k ≤ s.card) :
    ∃ z, (side s z true).card = k := by
  have pos : 0 < (s.powersetCard k).card := by
    rw [Finset.card_powersetCard]; exact Nat.choose_pos hk
  obtain ⟨t,ht⟩ := Finset.card_pos.mp pos
  obtain ⟨sub,size⟩ := Finset.mem_powersetCard.mp ht
  refine ⟨fun i => decide (i ∈ t),?_⟩
  have e : side s (fun i => decide (i ∈ t)) true = t := by
    ext i
    simp [side]
    exact fun h => sub h
  rw [e,size]

theorem denseMemory (s : Finset β) (t : ℕ) :
    remembers (complete s) t ↔ 2*t + s.card*s.card/4 < (complete s).card := by
  rw [exactThreshold]
  constructor
  · intro h
    obtain ⟨z,hz⟩ := partition s (s.card/2) (by omega)
    have a := splitSize s z
    have e : (side s z false).card * (side s z true).card = s.card*s.card/4 := by
      let x := (side s z false).card
      let y := (side s z true).card
      change x*y = _
      have q : x = y ∨ x = y+1 := by unfold x y; omega
      change x+y = s.card at a
      have d : 4*(x*y) ≤ s.card*s.card ∧ s.card*s.card < 4*(x*y)+4 := by
        rw [← a]; rcases q with u|u <;> rw [u] <;> constructor <;> nlinarith
      omega
    have m := monoCount s z
    rw [e] at m
    exact (Nat.add_lt_add_right (h z) _).trans_eq m
  · intro h z
    have a := monoCount s z
    have b : 4*((side s z false).card * (side s z true).card) ≤ s.card*s.card := by
      rw [← splitSize s z]
      nlinarith [Nat.mul_le_mul_left 1 (Nat.zero_le s.card),
        sq_nonneg (((side s z false).card : ℤ) - (side s z true).card)]
    omega

theorem denseDetail (s : Finset β) (hs : 2 ≤ s.card) (t : ℕ) :
    detail (complete s) t ↔ 2*t < s.card - 1 := by
  rw [detailThreshold]
  constructor
  · intro h
    obtain ⟨z,hz⟩ := partition s 1 (by omega)
    have a := h z
    rw [cutCount,hz,mul_one] at a
    have := splitSize s z
    omega
  · intro h z
    rw [cutCount]
    have a := splitSize s z
    by_cases x : (side s z false).card = 0
    · simp [x]
    by_cases y : (side s z true).card = 0
    · simp [y]
    right
    have b : 1 ≤ (side s z false).card := by omega
    have d : 1 ≤ (side s z true).card := by omega
    nlinarith [show 2*t+2 ≤ s.card by omega]

/-- A reader returning both the sign and an edge assignment consistent
with the original graph on every recorded edge. -/
def restores (E : Net β) (t : ℕ) :=
  ∃ read : View β → Bool × View β, ∀ c x y, close E t (labels c x) y →
    (read y).1 = c ∧ ∀ e ∈ E, (read y).2 e = labels c x e

omit [LinearOrder β] in
theorem both (E : Net β) (t : ℕ) :
    restores E t ↔ remembers E t ∧ detail E t := by
  classical
  constructor
  · rintro ⟨read,h⟩
    refine ⟨⟨fun y => (read y).1,fun c x y a => (h c x y a).1⟩,?_⟩
    intro c x u y a d
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e k
    obtain ⟨m,ne⟩ := Finset.mem_filter.mp k
    exact ne (((h c x y a).2 e m).symm.trans ((h c u y d).2 e m))
  · rintro ⟨⟨sign,h⟩,k⟩
    let recover (y : View β) (e : β × β) :=
      decide (∃ x, close E t (labels (sign y) x) y ∧ labels (sign y) x e = true)
    refine ⟨fun y => (sign y,recover y),?_⟩
    intro c x y a
    refine ⟨h _ _ _ a,?_⟩
    intro e m
    change recover y e = labels c x e
    simp only [recover,h c x y a]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨u,d,v⟩
      by_contra ne
      have empty := Finset.card_eq_zero.mp (k _ _ _ _ a d)
      have mem : e ∈ defects E (labels c x) (labels c u) :=
        Finset.mem_filter.mpr ⟨m,by rw [v]; exact ne⟩
      simp [empty] at mem
    · exact fun v => ⟨x,a,v⟩

theorem denseBoth (s : Finset β) (hs : 2 ≤ s.card) (t : ℕ) :
    restores (complete s) t ↔
      2*t + s.card*s.card/4 < (complete s).card ∧ 2*t < s.card - 1 := by
  rw [both,denseMemory,denseDetail s hs]
end Ordered
end
end DeepThought.CollectiveGap
