import PhaseLimit

namespace DeepThought.PhaseDensity
open DeepThought.PhaseCube
noncomputable section
open Classical
variable {α : Type} {q : ℕ} {d : ℝ}

def pack (S : Finset α) (P : Finset α → Prop) := S.powerset.filter P

def flag (P : Finset α → Prop) :=
  ∀ t : Finset α, t.Nonempty →
    (∀ i ∈ t, ∀ j ∈ t, ∃ u, P u ∧ i ∈ u ∧ j ∈ u) → P t

theorem link {P : Finset α → Prop} (h : flag P) (a : α) :
    flag (fun t => P (insert a t)) := by
  intro t ht g
  apply h _ (Finset.insert_nonempty _ _)
  obtain ⟨x,hx⟩ := ht
  intro i hi j hj
  rcases Finset.mem_insert.mp hi with rfl|hi₁ <;>
    rcases Finset.mem_insert.mp hj with rfl|hj₁
  · obtain ⟨u,v,_,_⟩ := g x hx x hx
    exact ⟨_,v,Finset.mem_insert_self _ _,Finset.mem_insert_self _ _⟩
  · obtain ⟨u,v,_,w⟩ := g x hx j hj₁
    exact ⟨_,v,Finset.mem_insert_self _ _,Finset.mem_insert_of_mem w⟩
  · obtain ⟨u,v,w,_⟩ := g i hi₁ x hx
    exact ⟨_,v,Finset.mem_insert_of_mem w,Finset.mem_insert_self _ _⟩
  · obtain ⟨u,v,w,z⟩ := g i hi₁ j hj₁
    exact ⟨_,v,Finset.mem_insert_of_mem w,Finset.mem_insert_of_mem z⟩

theorem density (r : ℕ) (S : Finset α) (P : Finset α → Prop)
    (f : flag P) (gap : ∀ t ⊆ S, P t → t.card+r ≤ S.card) :
    (pack S P).card * 4^r ≤ 2^S.card * 3^r := by
  induction r generalizing S P with
  | zero =>
    simpa [pack] using Finset.card_filter_le S.powerset P
  | succ r ih =>
    by_cases empty : (pack S P) = ∅
    · simp [empty]
    obtain ⟨t,ht⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    obtain ⟨ts,tp⟩ := Finset.mem_filter.mp ht
    have le := gap t (Finset.mem_powerset.mp ts) tp
    have ne : S.Nonempty := Finset.card_pos.mp (by omega)
    have no : ¬ P S := fun h => by have := gap S (by rfl) h; omega
    have missing := mt (f S ne) no
    push Not at missing
    obtain ⟨a,ha,b,hb,ban⟩ := missing
    let A := S.erase a
    let B := A.erase b
    let Q := fun u => P (insert a u)
    have asub : A ⊆ S := Finset.erase_subset _ _
    have an : A.card + 1 = S.card := Finset.card_erase_add_one ha
    have x := ih A P f (by
      intro u hu pu
      have := gap u (hu.trans asub) pu
      omega)
    have cover : pack S P ⊆ pack A P ∪ (pack B Q).image (insert a) := by
      intro u hu
      obtain ⟨us,pu⟩ := Finset.mem_filter.mp hu
      have su := Finset.mem_powerset.mp us
      by_cases au : a ∈ u
      · have bu : b ∉ u := fun h => ban u pu au h
        apply Finset.mem_union_right
        apply Finset.mem_image.mpr
        refine ⟨u.erase a,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,?_⟩,
          Finset.insert_erase au⟩
        · intro j hj
          obtain ⟨ja,ju⟩ := Finset.mem_erase.mp hj
          exact Finset.mem_erase.mpr ⟨by rintro rfl; contradiction,
            Finset.mem_erase.mpr ⟨ja,su ju⟩⟩
        · unfold Q
          rwa [Finset.insert_erase au]
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          (fun j hj => Finset.mem_erase.mpr ⟨by rintro rfl; contradiction,su hj⟩),pu⟩)
    have total : (pack S P).card ≤ (pack A P).card + (pack B Q).card :=
      (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_left Finset.card_image_le _))
    have y : (pack B Q).card * 4^r * 2 ≤ 2^A.card * 3^r := by
      by_cases ab : b = a
      · have nul : pack B Q = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro u hu
          exact ban _ (Finset.mem_filter.mp hu).2 (Finset.mem_insert_self _ _)
            (by rw [ab]; simp)
        simp [nul]
      have bn : B.card + 1 = A.card := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨ab,hb⟩)
      have z := ih B Q (link f a) (by
        intro u hu pu
        have ua : u ⊆ A := hu.trans (Finset.erase_subset _ _)
        have au : a ∉ u := fun h => Finset.notMem_erase a S (ua h)
        have g := gap (insert a u) (Finset.insert_subset ha (ua.trans asub)) pu
        rw [Finset.card_insert_of_notMem au] at g
        omega)
      rw [← bn,pow_succ]
      linarith
    rw [pow_succ,pow_succ,← an,pow_succ]
    linarith [Nat.mul_le_mul_right (4^r) total]

def inside (y : Field α q) (d : ℝ) (t : Finset α) :=
  ∃ c : Fin q → ℝ, ∀ i ∈ t, ∀ j, -d ≤ y i j - c j ∧ y i j - c j < d

theorem boxFlag (y : Field α q) (d : ℝ) : flag (inside y d) := by
  intro t ht h
  have a (j : Fin q) : ∃ i ∈ t, ∀ k ∈ t, y i j ≤ y k j :=
    Finset.exists_min_image t (fun i => y i j) ht
  choose i hi least using a
  refine ⟨fun j => y (i j) j + d,?_⟩
  intro k hk j
  obtain ⟨_,⟨c,g⟩,u,v⟩ := h (i j) (hi j) k hk
  constructor <;> linarith [least j k hk,(g _ u j).1,(g _ v j).2]

theorem boxDensity [Fintype α] (y : Field α q) (d : ℝ) (r : ℕ)
    (gap : ∀ t, inside y d t → t.card+r ≤ Fintype.card α) :
    Nat.card (Mask y d) * 4^r ≤ 2^Fintype.card α * 3^r := by
  let f (p : Mask y d) := Finset.univ.filter (fun i => p.val i = true)
  have inj : Function.Injective f := by
    intro p u eq
    apply Subtype.ext
    funext i
    rw [Bool.eq_iff_iff]
    simpa [f] using (show i ∈ f p ↔ i ∈ f u by rw [eq])
  have sub : Finset.univ.image f ⊆ pack Finset.univ (inside y d) := by
    intro t ht
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨c,w⟩ := p.property
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
      c,fun i hi => w i (Finset.mem_filter.mp hi).2⟩
  have b := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj,Finset.card_univ,← Nat.card_eq_fintype_card] at b
  apply le_trans (Nat.mul_le_mul_right _ b)
  simpa only [Finset.card_univ] using density r Finset.univ (inside y d) (boxFlag y d)
    (fun t _ ht => by simpa using gap t ht)

end
end DeepThought.PhaseDensity
