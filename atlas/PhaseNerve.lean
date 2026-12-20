import PhaseSpacing

namespace DeepThought.PhaseNerve
open DeepThought.PhaseDrift (Reports branch)
open DeepThought.PhaseSpacing (Pattern feasible Key near works)
noncomputable section

variable {n : ℕ} {r s d : ℝ} {y : Reports n}

/-- A strict Rips face, encoded by its membership bits. -/
def face (y : Reports n) (d : ℝ) (p : Pattern n) :=
  ∀ i j, p i = true → p j = true → y j - y i < 2*d

def shattered (y : Reports n) (s d : ℝ) (p : Pattern n) :=
  ∀ b : Pattern n, ∃ a, feasible y s d a ∧ ∀ i, p i = true → a i = b i

def common (y : Reports n) (s d : ℝ) (p : Pattern n) :=
  ∃ e : ℝ, |e| ≤ s ∧ ∀ i, p i = true → -d ≤ y i+e ∧ y i+e < d

theorem forced {p : Pattern n} (hd : 0 < d) (h : shattered y s d p) :
    face y d p := by
  intro i j hi hj
  by_cases e : j = i
  · subst j; linarith
  obtain ⟨a,⟨x,_,t⟩,m⟩ := h (fun k => decide (k = i))
  obtain ⟨u,hu,f⟩ := t i
  obtain ⟨v,hv,g⟩ := t j
  rw [m i hi,branch] at f
  rw [m j hj,branch] at g
  simp [e] at f g
  linarith [(abs_le.mp hu).2,(abs_le.mp hv).1]

theorem witness (hy : ∀ i, |y i| ≤ r) (hr : 0 ≤ r) (hd : 0 < d) (hs : r+d ≤ s)
    {p : Pattern n} (h : face y d p) : common y s d p := by
  let S := Finset.univ.filter (fun i => p i = true)
  by_cases m : S.Nonempty
  · obtain ⟨i,hi,min⟩ := Finset.exists_min_image S y m
    have l := abs_le.mp (hy i)
    refine ⟨-y i-d,by rw [abs_le]; constructor <;> linarith,?_⟩
    intro j hj
    have a := min j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)
    have b := h i j (Finset.mem_filter.mp hi).2 hj
    constructor <;> linarith
  · refine ⟨0,by rw [abs_zero]; linarith,?_⟩
    intro i hi
    exact (m ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩).elim

theorem independent {p : Pattern n} (hd : 0 < d) (h : common y s d p) :
    shattered y s d p := by
  obtain ⟨e,he,a⟩ := h
  intro b
  let t := fun i => if b i then d else -d
  refine ⟨fun i => branch (y i+e+t i),⟨e,he,fun i => ⟨t i,?_,rfl⟩⟩,?_⟩
  · unfold t; split <;> simp [abs_of_pos hd]
  · intro i hi
    have l := a i hi
    dsimp only [branch,t]
    cases b i <;> simp <;> linarith

theorem iffFace (hy : ∀ i, |y i| ≤ r) (hr : 0 ≤ r) (hd : 0 < d) (hs : r+d ≤ s)
    (p : Pattern n) : shattered y s d p ↔ face y d p :=
  ⟨forced hd,fun h => independent hd (witness hy hr hd hs h)⟩

def cell (y : Reports n) (d : ℝ) : Key y d → Pattern n
  | none => fun _ => false
  | some ⟨i,v⟩ => fun j =>
      if h : j ∈ near y d i then v ⟨j,h⟩ else decide (i = j)

theorem member (i j : Fin n) (v : ↥(near y d i) → Bool) (hd : 0 < d)
    (h : cell y d (some ⟨i,v⟩) j = true) : i ≤ j ∧ y j - y i < 2*d := by
  simp only [cell] at h
  split at h
  · next e =>
      have m := (Finset.mem_filter.mp e).2
      exact ⟨m.1.le,m.2⟩
  · simp only [decide_eq_true_eq] at h
    subst j; exact ⟨le_rfl,by linarith⟩

theorem sound (mono : Monotone y) (hd : 0 < d) (k : Key y d) :
    face y d (cell y d k) := by
  rcases k with _|⟨i,v⟩
  · intro j l h; contradiction
  · intro j l a b
    linarith [(member i l v hd b).2,mono (member i j v hd a).1]

theorem pivot (i : Fin n) (v : ↥(near y d i) → Bool) :
    cell y d (some ⟨i,v⟩) i = true := by simp [cell,near]

theorem below (i j : Fin n) (v : ↥(near y d i) → Bool) (h : j < i) :
    cell y d (some ⟨i,v⟩) j = false := by
  have m : j ∉ near y d i := by simp [near,not_lt.mpr h.le]
  simp [cell,m,ne_of_gt h]

theorem inject (y : Reports n) (d : ℝ) : Function.Injective (cell y d) := by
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
      simpa [cell,k.property] using congrFun h k.val
    rw [a]

theorem complete {p : Pattern n} (h : face y d p) : ∃ k, cell y d k = p := by
  let P := Finset.univ.filter (fun i => p i = true)
  by_cases a : P.Nonempty
  · let i := P.min' a
    have bi : p i = true := (Finset.mem_filter.mp (P.min'_mem a)).2
    refine ⟨some ⟨i,fun j => p j.val⟩,?_⟩
    funext j
    simp only [cell]
    split
    · rfl
    · next hn =>
      rw [Bool.eq_iff_iff,decide_eq_true_eq]
      constructor
      · rintro rfl; exact bi
      · intro q
        have l : i ≤ j := Finset.min'_le P j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,q⟩)
        exact l.eq_or_lt.resolve_right fun lt => hn
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt,h i j bi q⟩)
  · refine ⟨none,?_⟩
    funext i
    cases h : p i
    · rfl
    · exact (a ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩).elim

theorem faceCount (mono : Monotone y) (hd : 0 < d) :
    Nat.card {p // face y d p} = (∑ i, 2^(near y d i).card)+1 := by
  let f : Key y d → {p // face y d p} := fun k => ⟨_,sound mono hd k⟩
  have b : Function.Bijective f := by
    constructor
    · exact fun _ _ e => inject y d (congrArg Subtype.val e)
    · rintro ⟨p,h⟩
      obtain ⟨k,e⟩ := complete h
      exact ⟨k,Subtype.ext e⟩
  rw [← Nat.card_congr (Equiv.ofBijective f b),Nat.card_eq_fintype_card]
  exact DeepThought.PhaseSpacing.keyCount y d

theorem bits (hy : ∀ i, |y i| ≤ r) (mono : Monotone y) (hr : 0 ≤ r)
    (hd : 0 < d) (hs : r+d ≤ s) (p : r < 1/2) (q : r+(s+d) < 1) (k : ℕ) :
    (∃ E, works r s d y (k:=k) E) ↔ Nat.card {u // face y d u} ≤ 2^k := by
  rw [faceCount mono hd]
  exact DeepThought.PhaseSpacing.bits hy mono hr hd hs p q k

abbrev Seven := Fin 7 → ℕ
def left : Seven := ![0,1,5,6,7,9,12]
def right : Seven := ![0,1,3,6,7,8,12]
def reports (x : Seven) : Reports 7 := fun i => (x i:ℝ)/100

def distances (x : Seven) : List ℕ :=
  ((List.finRange 7).flatMap fun i =>
    ((List.finRange 7).filter (fun j => i < j)).map (fun j => x j-x i)).insertionSort (· ≤ ·)
def gaps (x : Seven) : List ℕ :=
  ((List.finRange 6).map (fun i => x i.succ - x i.castSucc)).insertionSort (· ≤ ·)

set_option maxHeartbeats 700000 in
theorem summaries : distances left = distances right ∧ gaps left = gaps right := by
  decide

def tally (x : Seven) : ℕ :=
  (∑ i : Fin 7, 2^(Finset.univ.filter (fun j : Fin 7 => i < j ∧ x j < x i + 9)).card) + 1

theorem tallyBridge (x : Seven) (h : ∀ i j, i ≤ j → x i ≤ x j) :
    Nat.card {p // face (reports x) (9/200) p} = tally x := by
  have m : Monotone (reports x) := by
    intro i j e
    exact div_le_div_of_nonneg_right (by exact_mod_cast h i j e) (by norm_num)
  rw [faceCount m (by norm_num)]
  have e (i : Fin 7) : near (reports x) (9/200) i =
      Finset.univ.filter (fun j : Fin 7 => i < j ∧ x j < x i + 9) := by
    ext j
    have a : (x j:ℝ)/100 - (x i:ℝ)/100 < 2*(9/200) ↔ x j < x i + 9 := by
      rw [show x j < x i + 9 ↔ (x j:ℝ) < (x i:ℝ)+9 by norm_cast]
      constructor <;> intro l <;> linarith
    rw [near,Finset.mem_filter,Finset.mem_filter]
    exact and_congr_right (fun _ => and_congr_right (fun _ => a))
  simp only [tally,e]

set_option maxHeartbeats 900000 in
theorem exampleCounts :
    Nat.card {p // face (reports left) (9/200) p} = 64 ∧
    Nat.card {p // face (reports right) (9/200) p} = 72 := by
  rw [tallyBridge left (by decide),tallyBridge right (by decide)]
  decide

end
end DeepThought.PhaseNerve
