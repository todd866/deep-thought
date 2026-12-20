import Mathlib
noncomputable section
namespace DeepThought.MomentNetwork
open Finset
variable {m : ℕ}

abbrev Links (m : ℕ) := Fin m → Finset (Fin m)
abbrev Values (m : ℕ) := Fin m → ℝ

-- The first two constraints permit arbitrary additional same-sign edges.
def Allowed (G P Q : Links m) (d : ℝ) (a b : Values m) :=
  (∀ i, ∀ j ∈ P i, |a i-a j| ≤ d) ∧
  (∀ i, ∀ j ∈ Q i, |b i-b j| ≤ d) ∧
  (∀ i, ∀ j ∈ G i, |a i-b j| ≤ d)

def gap (a b : Values m) := (∑ i, a i) - ∑ j, b j
def Optimal (G P Q : Links m) (d : ℝ) :=
  ∀ a b, Allowed G P Q d a b → |gap a b| ≤ m*d

def Matched (G : Links m) := ∃ e : Equiv.Perm (Fin m), ∀ i, e i ∈ G i

theorem hall (G : Links m) :
    Matched G ↔ ∀ S : Finset (Fin m), S.card ≤ (S.biUnion G).card := by
  rw [Finset.all_card_le_biUnion_card_iff_exists_injective]
  constructor
  · rintro ⟨e,h⟩; exact ⟨e,e.injective,h⟩
  · rintro ⟨f,h,u⟩; exact ⟨Equiv.ofBijective f h.bijective_of_finite,u⟩

theorem paired {G : Links m} (h : Matched G) (P Q : Links m) (d : ℝ) :
    Optimal G P Q d := by
  obtain ⟨e,w⟩ := h
  intro a b v
  rw [gap,← Equiv.sum_comp e b,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simpa using Finset.sum_le_sum (s:=univ) (fun i _ => v.2.2 i (e i) (w i))

def flag (S : Finset (Fin m)) (d : ℝ) (i : Fin m) : ℝ := if i ∈ S then d else 0

theorem flagSum (S : Finset (Fin m)) (d : ℝ) :
    ∑ i, flag S d i = S.card*d := by
  simp [flag]

theorem obstruction (G P Q : Links m) (S : Finset (Fin m)) {d : ℝ} (hd : 0 ≤ d) :
    ∃ a b, Allowed G P Q d a b ∧
      gap a b = (m + (S.card:ℝ) - (S.biUnion G).card)*d := by
  refine ⟨fun i => d+flag S d i,flag (S.biUnion G) d,?_,?_⟩
  · refine ⟨?_,?_,?_⟩
    · intro i j _; simp only [flag]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith
    · intro i j _; unfold flag; split_ifs <;> rw [abs_le] <;> constructor <;> linarith
    · intro i j hj
      by_cases u : i ∈ S
      · have v : j ∈ S.biUnion G := mem_biUnion.mpr ⟨i,u,hj⟩
        simp [flag,u,v,abs_of_nonneg hd]
      · simp only [flag,u,ite_false]
        split <;> rw [abs_le] <;> constructor <;> linarith
  · rw [gap,Finset.sum_add_distrib,flagSum,flagSum]
    simp [Finset.sum_const]; ring

theorem classification (G P Q : Links m) {d : ℝ} (hd : 0 < d) :
    Optimal G P Q d ↔ Matched G := by
  refine ⟨?_,fun h => paired h P Q d⟩
  intro h
  apply (hall G).mpr
  intro S
  obtain ⟨a,b,r,e⟩ := obstruction G P Q S hd.le
  have w := (abs_le.mp (h a b r)).2
  rw [e] at w
  have t := (mul_le_mul_iff_left₀ hd).mp w
  have v : (S.card:ℝ) ≤ (S.biUnion G).card := by linarith
  exact_mod_cast v

theorem floorBound (G P Q : Links m) {d : ℝ} (hd : 0 ≤ d) :
    ∃ a b, Allowed G P Q d a b ∧ gap a b = m*d := by
  simpa using obstruction G P Q ∅ hd

abbrev Edges (m : ℕ) := Finset (Fin m × Fin m)
def remove (G : Links m) (D : Edges m) : Links m :=
  fun i => (G i).filter (fun j => (i,j) ∉ D)

def cut (G : Links m) (S T : Finset (Fin m)) : Edges m :=
  univ.filter (fun e => e.1 ∈ S ∧ e.2 ∈ G e.1 ∧ e.2 ∉ T)

theorem cutTest (G : Links m) (S T : Finset (Fin m)) (D : Edges m) :
    S.biUnion (remove G D) ⊆ T ↔ cut G S T ⊆ D := by
  constructor
  · intro h
    rintro ⟨i,j⟩ e
    obtain ⟨_,hi,hj,no⟩ := mem_filter.mp e
    by_contra w
    exact no (h (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hj,w⟩⟩))
  · intro h j hj
    obtain ⟨i,hi,r⟩ := mem_biUnion.mp hj
    obtain ⟨u,v⟩ := mem_filter.mp r
    by_contra ne
    exact v (h (mem_filter.mpr ⟨mem_univ _,hi,u,ne⟩))

theorem resilience (G P Q : Links m) (r : ℕ) {d : ℝ} (hd : 0 < d) :
    (∀ D : Edges m, D.card ≤ r → Optimal (remove G D) P Q d) ↔
    ∀ S T : Finset (Fin m), T.card < S.card → r < (cut G S T).card := by
  constructor
  · intro h S T lt
    by_contra! small
    have pair := (classification _ _ _ hd).mp (h (cut G S T) small)
    have sub := (cutTest G S T _).mpr (Finset.Subset.refl (cut G S T))
    exact (not_le.mpr lt) (((hall _).mp pair S).trans (card_le_card sub))
  · intro h D small
    apply (classification _ _ _ hd).mpr
    apply (hall _).mpr
    intro S
    by_contra! lt
    have sub := (cutTest G S (S.biUnion (remove G D)) D).mp (Finset.Subset.refl _)
    exact (not_le.mpr (h S _ lt)) ((card_le_card sub).trans small)

def Safe (G P Q : Links m) (r : ℕ) (d : ℝ) :=
  ∀ D : Edges m, D.card ≤ r → Optimal (remove G D) P Q d

theorem degree {G P Q : Links m} {r : ℕ} {d : ℝ} (hd : 0 < d) (h : Safe G P Q r d)
    (i : Fin m) : r < (G i).card := by
  by_contra! le
  let D := (G i).image (fun j => (i,j))
  have e := (classification _ _ _ hd).mp (h D (card_image_le.trans le))
  obtain ⟨f,hf⟩ := e
  obtain ⟨edge,keep⟩ := mem_filter.mp (hf i)
  exact keep (mem_image.mpr ⟨f i,edge,rfl⟩)

theorem budget {G P Q : Links m} {r : ℕ} {d : ℝ} (hd : 0 < d) (h : Safe G P Q r d) :
    m*(r+1) ≤ ∑ i, (G i).card := by
  simpa using (Finset.sum_le_sum (s:=univ) (fun i _ => Nat.succ_le_of_lt (degree hd h i)))

variable [NeZero m]

def cyclic (R : Finset (Fin m)) : Links m := fun i => R.image (fun a => i+a)

omit [NeZero m] in
theorem cyclicCost (R : Finset (Fin m)) : ∑ i, (cyclic R i).card = m*R.card := by
  have e (i : Fin m) : (cyclic R i).card = R.card :=
    Finset.card_image_of_injective R (fun _ _ h => add_left_cancel h)
  simp [e]

theorem cyclicSafe (R : Finset (Fin m)) (P Q : Links m) (r : ℕ) (d : ℝ)
    (enough : r < R.card) : Safe (cyclic R) P Q r d := by
  intro D hd
  let used := D.image (fun e => e.2-e.1)
  have small : used.card < R.card := lt_of_le_of_lt (card_image_le.trans hd) enough
  obtain ⟨a,ha,clean⟩ := exists_mem_notMem_of_card_lt_card small
  apply paired
  refine ⟨Equiv.addRight a,fun i => ?_⟩
  change i+a ∈ (cyclic R i).filter (fun j => (i,j) ∉ D)
  refine mem_filter.mpr ⟨mem_image.mpr ⟨a,ha,rfl⟩,?_⟩
  intro bad
  exact clean (mem_image.mpr ⟨(i,i+a),bad,by simp⟩)

theorem sharpBudget (P Q : Links m) {r : ℕ} (hr : r < m) {d : ℝ} (hd : 0 < d) :
    IsLeast {k : ℕ | ∃ G, Safe G P Q r d ∧ (∑ i, (G i).card) = k} (m*(r+1)) := by
  let emb : Fin (r+1) ↪ Fin m := ⟨fun i => ⟨i.val,by omega⟩,
    fun i j h => Fin.ext (congrArg (fun a : Fin m => a.val) h)⟩
  let R := (univ : Finset (Fin (r+1))).map emb
  have e : R.card = r+1 := by simp [R]
  constructor
  · exact ⟨cyclic R,cyclicSafe R P Q r d (by omega),by rw [cyclicCost,e]⟩
  rintro _ ⟨G,h,rfl⟩
  exact budget hd h

end DeepThought.MomentNetwork
