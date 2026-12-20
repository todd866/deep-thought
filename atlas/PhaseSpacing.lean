import PhaseDrift

namespace DeepThought.PhaseSpacing
open DeepThought.PhaseDrift (Reports Inputs branch)
open DeepThought.PhaseHidden (middle zero)
open DeepThought.PhaseOrder (gate probe)
noncomputable section

variable {n : ℕ} {r s d : ℝ} {y : Reports n}
abbrev Pattern (n : ℕ) := Fin n → Bool

def feasible (y : Reports n) (s d : ℝ) (b : Pattern n) :=
  ∃ e : ℝ, |e| ≤ s ∧ ∀ i, ∃ t : ℝ, |t| ≤ d ∧ branch (y i + e + t) = b i

def near (y : Reports n) (d : ℝ) (i : Fin n) :=
  Finset.univ.filter (fun j => i < j ∧ y j - y i < 2*d)

abbrev Key (y : Reports n) (d : ℝ) :=
  Option ((i : Fin n) × (↥(near y d i) → Bool))

def unpack (y : Reports n) (d : ℝ) : Key y d → Pattern n
  | none => fun _ => false
  | some ⟨i,v⟩ => fun j =>
      if h : j ∈ near y d i then v ⟨j,h⟩ else decide (i ≤ j)

theorem pivot (i : Fin n) (v : ↥(near y d i) → Bool) :
    unpack y d (some ⟨i,v⟩) i = true := by simp [unpack,near]

theorem below (i j : Fin n) (v : ↥(near y d i) → Bool) (h : j < i) :
    unpack y d (some ⟨i,v⟩) j = false := by
  have m : j ∉ near y d i := by simp [near,not_lt.mpr h.le]
  simp [unpack,m,not_le.mpr h]

theorem inject (y : Reports n) (d : ℝ) : Function.Injective (unpack y d) := by
  rintro (_|⟨i,v⟩) (_|⟨j,w⟩) h
  · rfl
  · have a := congrFun h j
    rw [pivot] at a
    contradiction
  · have a := congrFun h i
    rw [pivot] at a
    contradiction
  · have e : i = j := by
      rcases lt_trichotomy i j with l|l|l
      · have a := congrFun h i
        rw [pivot,below _ _ _ l] at a
        contradiction
      · exact l
      · have a := congrFun h j
        rw [pivot,below _ _ _ l] at a
        contradiction
    subst j
    have a : v = w := by
      funext k
      simpa [unpack,k.property] using congrFun h k.val
    rw [a]

theorem realise (hy : ∀ i, |y i| ≤ r) (mono : Monotone y)
    (hr : 0 ≤ r) (hd : 0 < d) (hs : r+d ≤ s) (k : Key y d) :
    feasible y s d (unpack y d k) := by
  cases k with
  | none =>
    refine ⟨-r,by rw [abs_le]; constructor <;> linarith,?_⟩
    intro i
    refine ⟨-d,by simp [abs_of_pos hd],?_⟩
    simp [branch,unpack]
    linarith [(abs_le.mp (hy i)).2]
  | some k =>
    obtain ⟨i,v⟩ := k
    have b := abs_le.mp (hy i)
    refine ⟨-y i-d,by rw [abs_le]; constructor <;> linarith,?_⟩
    intro j
    by_cases e : j ∈ near y d i
    · have m := (Finset.mem_filter.mp e).2
      have l := mono m.1.le
      simp only [unpack,dite_eq_left e]
      cases v ⟨j,e⟩
      · refine ⟨-d,by simp [abs_of_pos hd],?_⟩
        simp [branch]; linarith [m.2]
      · refine ⟨d,by simp [abs_of_pos hd],?_⟩
        simp [branch]; linarith
    · simp only [unpack,dite_eq_right e]
      rcases le_or_gt i j with l|l
      · refine ⟨d,by simp [abs_of_pos hd],?_⟩
        simp [branch,l]; linarith [mono l]
      · refine ⟨-d,by simp [abs_of_pos hd],?_⟩
        simp [branch,not_le.mpr l]; linarith [mono l.le]

theorem cover {b : Pattern n} (h : feasible y s d b) :
    ∃ k, unpack y d k = b := by
  obtain ⟨e,_,m⟩ := h
  let P := Finset.univ.filter (fun i => b i = true)
  by_cases a : P.Nonempty
  · let i := P.min' a
    have bi : b i = true := (Finset.mem_filter.mp (P.min'_mem a)).2
    obtain ⟨t,ht,et⟩ := m i
    rw [bi,branch,decide_eq_true_eq] at et
    refine ⟨some ⟨i,fun j => b j.val⟩,?_⟩
    funext j
    simp only [unpack]
    split
    · rfl
    · next hn =>
      rw [Bool.eq_iff_iff,decide_eq_true_eq]
      constructor
      · intro l
        rcases l.eq_or_lt with rfl|l
        · exact bi
        have g : 2*d ≤ y j-y i := by
          by_contra! f
          exact hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,l,f⟩)
        obtain ⟨u,hu,eu⟩ := m j
        rw [← eu,branch,decide_eq_true_eq]
        linarith [(abs_le.mp ht).2,(abs_le.mp hu).1]
      · intro q
        exact Finset.min'_le P j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,q⟩)
  · refine ⟨none,?_⟩
    funext i
    cases h : b i
    · rfl
    · exact (a ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩).elim

theorem keyCount (y : Reports n) (d : ℝ) :
    Fintype.card (Key y d) = (∑ i, 2^(near y d i).card)+1 := by
  simp [Key,Fintype.card_sigma]

def fits (r s d : ℝ) (y z : Reports n) (u : Inputs n) (b : Pattern n) :=
  feasible y s d b ∧ ∀ i, |gate (u i)-y i| ≤ r ∧ |probe (b i) (u i)-z i| ≤ r

theorem recover {z : Reports n} {u v : Inputs n} {b : Pattern n}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hd : 0 ≤ d) (p : r < 1/2) (q : r+(s+d) < 1)
    (a : fits r s d y z u b) (c : fits r s d y z v b) : u = v := by
  obtain ⟨e,he,h⟩ := a.1
  funext i
  obtain ⟨t,ht,eq⟩ := h i
  have m : |e+t| ≤ s+d := (abs_add_le _ _).trans (add_le_add he ht)
  have j := (DeepThought.PhaseOrder.comparator r (s+d) hr (add_nonneg hs hd)).mpr
    ⟨p,q⟩ (fun _ => e+t) (fun _ => m)
  apply j _ _ (y i) (z i) (a.2 i).1 (c.2 i).1
  · rw [DeepThought.PhaseOrder.policy,← add_assoc]
    exact (show |probe (branch (y i+e+t)) (u i)-z i| ≤ r by rw [eq]; exact (a.2 i).2)
  · rw [DeepThought.PhaseOrder.policy,← add_assoc]
    exact (show |probe (branch (y i+e+t)) (v i)-z i| ≤ r by rw [eq]; exact (c.2 i).2)

def works (r s d : ℝ) (y : Reports n) {k : ℕ}
    (E : Inputs n → Pattern n → Reports n → Fin k → Bool) :=
  ∀ u v b c z, fits r s d y z u b → fits r s d y z v c →
    E u b z = E v c z → u = v

theorem bits (hy : ∀ i, |y i| ≤ r) (mono : Monotone y) (hr : 0 ≤ r)
    (hd : 0 < d) (hs : r+d ≤ s) (p : r < 1/2) (q : r+(s+d) < 1) (k : ℕ) :
    (∃ E, works r s d y (k:=k) E) ↔ (∑ i, 2^(near y d i).card)+1 ≤ 2^k := by
  rw [← keyCount]
  constructor
  · rintro ⟨E,ok⟩
    let U := fun (a : Key y d) i => middle (unpack y d a i)
    have good (a : Key y d) : fits r s d y 0 (U a) (unpack y d a) := by
      refine ⟨realise hy mono hr hd hs a,?_⟩
      intro i
      simp only [U,(zero _).1,(zero _).2,Pi.zero_apply,zero_sub,abs_neg,neg_zero,abs_zero]
      exact ⟨hy i,hr⟩
    have inj : Function.Injective (fun a => E (U a) (unpack y d a) 0) := by
      intro a b e
      have h := ok _ _ _ _ _ (good a) (good b) e
      apply inject
      funext i
      exact congrArg Prod.fst (congrFun h i)
    simpa only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using
      Fintype.card_le_of_injective _ inj
  · intro m
    have h : Fintype.card (Key y d) ≤ Fintype.card (Fin k → Bool) := by
      simpa only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using m
    obtain ⟨enc⟩ := Function.Embedding.nonempty_of_card_le h
    let pack := Function.invFun (unpack y d)
    have left : Function.LeftInverse pack (unpack y d) := Function.leftInverse_invFun (inject y d)
    refine ⟨fun _ b _ => enc (pack b),?_⟩
    intro u v b c z a g e
    have t : b = c := by
      obtain ⟨i,rfl⟩ := cover a.1
      obtain ⟨j,rfl⟩ := cover g.1
      have l := enc.injective e
      rw [left i,left j] at l
      rw [l]
    subst c
    exact recover hr (by linarith) hd.le p q a g

end
end DeepThought.PhaseSpacing
