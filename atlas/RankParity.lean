import RankJoint
namespace DeepThought.RankParity
open DeepThought.RankJoint
variable {I : Type} [Fintype I] [DecidableEq I]

def flip (i : I) (x : I → Bool) (j : I) := if j = i then !x j else x j

def Detects (C : Finset (I → Bool)) :=
  ∀ i x, x ∈ C → flip i x ∉ C

variable {C : Finset (I → Bool)}

omit [Fintype I] in
theorem twice (i : I) : Function.Involutive (flip i) := by
  intro x
  funext j
  by_cases h : j = i <;> simp [flip,h]

theorem injectComplement (h : Detects C) (i : I) :
    C.image (flip i) ⊆ Cᶜ ∧ (C.image (flip i)).card = C.card := by
  refine ⟨?_,Finset.card_image_of_injective _ (twice i).injective⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
  exact Finset.mem_compl.mpr (h i x hx)

theorem capacity (h : Detects C) (i : I) : 2*C.card ≤ Fintype.card (I → Bool) := by
  obtain ⟨s,e⟩ := injectComplement h i
  have u := Finset.card_le_card s
  rw [e,Finset.card_compl] at u
  have := Finset.card_le_univ C
  omega

theorem forced (h : Detects C) (full : 2*C.card = Fintype.card (I → Bool))
    (i : I) (x : I → Bool) : flip i x ∈ C ↔ x ∉ C := by
  obtain ⟨s,e⟩ := injectComplement h i
  have a : C.image (flip i) = Cᶜ := Finset.eq_of_subset_of_card_le s (by
    rw [e,Finset.card_compl]; omega)
  constructor
  · exact fun hx hc => h i x hc hx
  · intro hx
    have m := Finset.mem_compl.mpr hx
    rw [← a] at m
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp m
    rwa [twice i y]

def mask (s : Finset I) (x : I → Bool) (i : I) := if i ∈ s then !x i else x i

theorem parity (h : Detects C) (full : 2*C.card = Fintype.card (I → Bool))
    (s : Finset I) (x : I → Bool) :
    mask s x ∈ C ↔ (x ∈ C ↔ s.card % 2 = 0) := by
  induction s using Finset.induction_on with
  | empty => simp [show mask ∅ x = x by funext i; simp [mask]]
  | @insert i s hi ih =>
    have e : mask (insert i s) x = flip i (mask s x) := by
      funext j
      by_cases t : j = i <;> simp [mask,flip,t,hi]
    rw [e,forced h full,ih,Finset.card_insert_of_notMem hi]
    by_cases t : x ∈ C <;> simp [t] <;> omega

theorem hidden (h : Detects C) (full : 2*C.card = Fintype.card (I → Bool))
    (view : I → Prop) (i : I) (miss : ¬ view i) (x : I → Bool) :
    ∃ y, (∀ j, view j → y j = x j) ∧ (y ∈ C ↔ x ∉ C) := by
  refine ⟨flip i x,?_,forced h full i x⟩
  intro j hj
  simp [flip,show j ≠ i by intro e; subst j; contradiction]

theorem eightBits (C : Finset (Fin 8 → Bool)) (h : Detects C) (size : C.card = 128)
    (x : Fin 8 → Bool) (s : Finset (Fin 8)) (hx : x ∈ C) :
    mask s x ∈ C ↔ s.card % 2 = 0 := by
  simpa [hx] using parity h (by simp [size]) s x

def evenCode (J : Type) [Fintype J] [DecidableEq J] : Finset (J → Bool) :=
  Finset.univ.filter (fun x => (Finset.univ.filter (fun i => x i = true)).card % 2 = 0)

theorem evenFlip (i : I) (x : I → Bool) :
    flip i x ∈ evenCode I ↔ x ∉ evenCode I := by
  let s := Finset.univ.filter (fun j => x j = true)
  let t := Finset.univ.filter (fun j => flip i x j = true)
  have e : s.erase i = t.erase i := by
    ext j
    by_cases z : j = i <;> simp [s,t,z,flip]
  simp only [evenCode,Finset.mem_filter,Finset.mem_univ,true_and]
  change t.card % 2 = 0 ↔ ¬ s.card % 2 = 0
  by_cases u : x i = true
  · have a : i ∈ s := by simp [s,u]
    have b : i ∉ t := by simp [t,flip,u]
    rw [Finset.erase_eq_of_notMem b] at e
    have := Finset.card_erase_add_one a
    rw [e] at this
    omega
  · have a : i ∉ s := by simp [s,u]
    have b : i ∈ t := by simp [t,flip,u]
    rw [Finset.erase_eq_of_notMem a] at e
    have := Finset.card_erase_add_one b
    rw [← e] at this
    omega

theorem fullEven (i : I) : Detects (evenCode I) ∧
    2*(evenCode I).card = Fintype.card (I → Bool) := by
  have h : Detects (evenCode I) := fun j x hx m => (evenFlip j x).mp m hx
  have e : (evenCode I).image (flip i) = (evenCode I)ᶜ := by
    apply Finset.Subset.antisymm (injectComplement h i).1
    intro x hx
    exact Finset.mem_image.mpr ⟨flip i x,(evenFlip i x).mpr (Finset.mem_compl.mp hx),twice i x⟩
  have u := (injectComplement h i).2
  rw [e,Finset.card_compl] at u
  have := Finset.card_le_univ (evenCode I)
  exact ⟨h,by omega⟩

theorem protectedRecords : Detects (evenCode (Fin 8)) ∧
    Nonempty (Record7 ≃ ↥(evenCode (Fin 8))) := by
  obtain ⟨h,e⟩ := fullEven (0 : Fin 8)
  simp at e
  refine ⟨h,⟨Fintype.equivOfCardEq ?_⟩⟩
  simp [Record7,Pair]
  omega

theorem uniqueRepair (h : Detects C) (full : 2*C.card = Fintype.card (I → Bool))
    (i : I) (x : I → Bool) : ∃! y, y ∈ C ∧ ∀ j, j ≠ i → y j = x j := by
  have alt (y : I → Bool) (hy : ∀ j, j ≠ i → y j = x j) : y = x ∨ y = flip i x := by
    by_cases e : y i = x i
    · left; funext j; by_cases t : j = i
      · rwa [t]
      · exact hy j t
    · right; funext j; by_cases t : j = i
      · subst j; simp only [flip,ite_true]; revert e; cases y i <;> cases x i <;> decide
      · simp [flip,t,hy j t]
  by_cases a : x ∈ C
  · refine ⟨x,⟨a,fun _ _ => rfl⟩,?_⟩
    rintro y ⟨b,c⟩
    exact (alt y c).resolve_right (by intro e; subst y; exact h i x a b)
  · refine ⟨flip i x,⟨(forced h full i x).mpr a,fun j hj => by simp [flip,hj]⟩,?_⟩
    rintro y ⟨b,c⟩
    exact (alt y c).resolve_left (by intro e; subst y; exact a b)
end DeepThought.RankParity
