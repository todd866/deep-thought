import MomentTopology
noncomputable section
namespace DeepThought.MomentDecision
open MomentTopology Set

abbrev Stream (T : ℝ) := Window T → ℝ

def Fits (L : ℕ) {T : ℝ} (δ : ℝ) (a : Cube) (y : Stream T) :=
  ∀ t, |trace L T a t - y t| ≤ δ

def Reliable (L : ℕ) {T : ℝ} (A B : Set Cube) (D : Stream T → Prop) :=
  ∃ δ : ℝ, 0 < δ ∧ (∀ a ∈ A, ∀ y, Fits L δ a y → D y) ∧
    ∀ b ∈ B, ∀ y, Fits L δ b y → ¬ D y

def Fixed (L : ℕ) (T : ℝ) (A B : Set Cube) :=
  ∃ (D : Stream T → Prop) (s : Finset (Window T)), Reliable L A B D ∧
    ∀ y z, (∀ t ∈ s, y t = z t) → (D y ↔ D z)

def Adaptive (L : ℕ) (T : ℝ) (A B : Set Cube) :=
  ∃ D : Stream T → Prop, Reliable L A B D ∧
    ∀ y, ∃ s : Finset (Window T), ∀ z, (∀ t ∈ s, y t = z t) → (D y ↔ D z)

theorem relax {L T A B} (h : Fixed L T A B) : Adaptive L T A B := by
  obtain ⟨D,s,r,e⟩ := h
  exact ⟨D,r,fun y => ⟨s,e y⟩⟩

theorem mimic {L : ℕ} {T δ : ℝ} (hd : 0 < δ) {A : Set Cube} {u : Cube}
    (hu : u ∈ closure A) (s : Finset (Window T)) :
    ∃ a ∈ A, ∃ y : Stream T, Fits L δ a y ∧ ∀ t ∈ s, trace L T u t = y t := by
  classical
  let U := ⋂ t ∈ s, {a : Cube | |trace L T a t - trace L T u t| < δ}
  have op : IsOpen U := by
    apply isOpen_biInter_finset
    intro t _
    exact isOpen_lt ((sample L t).sub continuous_const).abs continuous_const
  obtain ⟨a,h,ha⟩ := mem_closure_iff.mp hu U op (by simp [U,hd])
  refine ⟨a,ha,fun t => if t ∈ s then trace L T u t else trace L T a t,?_,?_⟩
  · intro t
    dsimp only; split
    · rename_i ht; exact (show |trace L T a t - trace L T u t| < δ from
        mem_iInter₂.mp h t ht).le
    · simpa using hd.le
  · intro t ht; simp [ht]

theorem necessary {L T A B} (h : Adaptive L T A B) :
    Disjoint (closure A) (closure B) := by
  obtain ⟨D,⟨δ,hd,yes,no⟩,paths⟩ := h
  rw [Set.disjoint_left]
  intro u ha hb
  obtain ⟨s,e⟩ := paths (trace L T u)
  obtain ⟨a,aa,y,hy,ey⟩ := mimic (L:=L) hd ha s
  obtain ⟨b,bb,z,hz,ez⟩ := mimic (L:=L) hd hb s
  exact no b bb z hz ((e z ez).mp ((e y ey).mpr (yes a aa y hy)))

theorem schedule (L : ℕ) {T : ℝ} (ht : 0 < T) {A B : Set Cube}
    (h : Disjoint (closure A) (closure B)) :
    ∃ (s : Finset (Window T)) (δ : ℝ), 0 < δ ∧
      ∀ a ∈ A, ∀ b ∈ B, ∃ t ∈ s, δ < |trace L T a t - trace L T b t| := by
  classical
  let U (i : Test T) := {p : Cube × Cube |
      i.2.val < |trace L T p.1 i.1 - trace L T p.2 i.1|}
  have op (i : Test T) : IsOpen (U i) := isOpen_lt continuous_const
    (((sample L i.1).comp continuous_fst).sub ((sample L i.1).comp continuous_snd)).abs
  have cover : closure A ×ˢ closure B ⊆ ⋃ i, U i := by
    rintro ⟨a,b⟩ ⟨ha,hb⟩
    have ne : a ≠ b := fun e => Set.disjoint_left.mp h ha (e.symm ▸ hb)
    obtain ⟨t,e⟩ := Function.ne_iff.mp ((embedding L ht).injective.ne ne)
    have pos := abs_pos.mpr (sub_ne_zero.mpr e)
    exact Set.mem_iUnion.mpr ⟨(t,⟨_,half_pos pos⟩),half_lt_self pos⟩
  obtain ⟨s,hs⟩ := (isClosed_closure.isCompact.prod isClosed_closure.isCompact).elim_finite_subcover U op cover
  obtain ⟨δ,hδ,m⟩ := margin s
  refine ⟨s.image Prod.fst,δ,hδ,?_⟩
  intro a ha b hb
  obtain ⟨i,hi,r⟩ := Set.mem_iUnion₂.mp (hs (show (a,b) ∈ closure A ×ˢ closure B from
    ⟨subset_closure ha,subset_closure hb⟩))
  exact ⟨i.1,Finset.mem_image_of_mem _ hi,lt_of_le_of_lt (m i hi) r⟩

theorem decoder {L : ℕ} {T δ : ℝ} {A B : Set Cube} (s : Finset (Window T))
    (hd : 0 < δ) (sep : ∀ a ∈ A, ∀ b ∈ B, ∃ t ∈ s, δ < |trace L T a t - trace L T b t|) :
    Fixed L T A B := by
  let D : Stream T → Prop := fun y => ∃ a ∈ A, ∀ t ∈ s, |trace L T a t - y t| ≤ δ/2
  refine ⟨D,s,⟨δ/2,half_pos hd,fun a ha y hy => ⟨a,ha,fun t _ => hy t⟩,?_⟩,?_⟩
  · rintro b hb y hy ⟨a,ha,fit⟩
    obtain ⟨t,u,v⟩ := sep a ha b hb
    have f := abs_le.mp (fit t u)
    have g := abs_le.mp (hy t)
    exact (not_le.mpr v) (abs_le.mpr (by constructor <;> linarith))
  intro y z eq
  constructor
  · rintro ⟨a,ha,r⟩
    exact ⟨a,ha,fun t u => by rw [← eq t u]; exact r t u⟩
  · rintro ⟨a,ha,r⟩
    exact ⟨a,ha,fun t u => by rw [eq t u]; exact r t u⟩

theorem sufficient (L : ℕ) {T : ℝ} (ht : 0 < T) {A B : Set Cube}
    (h : Disjoint (closure A) (closure B)) : Fixed L T A B := by
  obtain ⟨s,δ,hd,sep⟩ := schedule L ht h
  exact decoder s hd sep

theorem criterion (L : ℕ) {T : ℝ} (ht : 0 < T) (A B : Set Cube) :
    (Adaptive L T A B ↔ Disjoint (closure A) (closure B)) ∧
    (Adaptive L T A B ↔ Fixed L T A B) :=
  ⟨⟨necessary,fun h => relax (sufficient L ht h)⟩,⟨fun h => sufficient L ht (necessary h),relax⟩⟩

theorem noTotal {L T A B} (h : Adaptive L T A B) (all : A ∪ B = Set.univ)
    (a : A.Nonempty) (b : B.Nonempty) : False := by
  letI : ConnectedSpace (Set.Icc (-1:ℝ) 1) :=
    isConnected_iff_connectedSpace.mp (isConnected_Icc (by norm_num))
  have conn : IsPreconnected (Set.univ : Set Cube) := isPreconnected_univ
  have sep := Set.disjoint_left.mp (necessary h)
  obtain ⟨u,hu⟩ := a
  obtain ⟨v,hv⟩ := b
  have cover : Set.univ ⊆ (closure A)ᶜ ∪ (closure B)ᶜ := by
    intro x _
    by_cases e : x ∈ closure A
    · exact Or.inr (sep e)
    · exact Or.inl e
  obtain ⟨x,_,p,q⟩ := conn _ _ isClosed_closure.isOpen_compl isClosed_closure.isOpen_compl
    cover ⟨v,Set.mem_univ _,fun e => sep e (subset_closure hv)⟩
    ⟨u,Set.mem_univ _,sep (subset_closure hu)⟩
  have hx : x ∈ A ∪ B := by rw [all]; trivial
  exact hx.elim (fun e => p (subset_closure e)) (fun e => q (subset_closure e))

def Binary (A : Set Cube) := ∀ a ∈ A, ∀ j, |state a j| = 1

theorem binaryCriterion (L : ℕ) {T : ℝ} (ht : 0 < T) {A B : Set Cube}
    (ha : Binary A) (hb : Binary B) :
    Adaptive L T A B ↔ ∃ n : ℕ, ∀ a ∈ A, ∀ b ∈ B, ∃ j < n, a j ≠ b j := by
  constructor
  · intro h
    obtain ⟨s,δ,hd,sep⟩ := schedule L ht (necessary h)
    obtain ⟨n,r⟩ := hiddenTail hd
    refine ⟨n,?_⟩
    intro a aa b bb
    obtain ⟨t,_,e⟩ := sep a aa b bb
    by_contra! same
    exact (not_lt.mpr e.le) (r a b same L t t.property.1.le)
  rintro ⟨n,r⟩
  obtain ⟨s,δ,hd,h⟩ := finiteRead L ht (by norm_num : (0:ℝ) < 1) n
  apply relax
  apply decoder s hd
  intro a aa b bb
  by_contra! same
  obtain ⟨j,hj,ne⟩ := r a aa b bb
  have eq := h a b same j hj
  apply ne
  apply Subtype.ext
  change state a j = state b j
  have z := abs_lt.mp eq
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (ha a aa j) with p|p <;>
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (hb b bb j) with q|q <;> linarith

end DeepThought.MomentDecision
