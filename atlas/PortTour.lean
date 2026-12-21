import Mathlib
namespace DeepThought.PortTour
noncomputable section

variable {A X : Type*} {N : ℕ}

/-- Blank at preparation, then exactly the requested message for N observations. -/
structure Store (F : X → X) (init : A → X) (out : X → Option A) (N : ℕ) : Prop where
  rev : Function.Injective F
  distinct : Function.Injective init
  blank : ∀ a, out (init a) = none
  holds : ∀ a i, 0 < i → i ≤ N → out (F^[i] (init a)) = some a

variable {F : X → X} {init : A → X} {out : X → Option A}

def slot (F : X → X) (init : A → X) (p : A × Fin (N+1)) := F^[p.2.val] (init p.1)

theorem no_overlap (s : Store F init out N) (a b : A) (i j : ℕ)
    (lt : i < j) (hi : j ≤ N) (eq : F^[i] (init a) = F^[j] (init b)) : False := by
  rw [show j = i + (j-i) by omega, Function.iterate_add_apply] at eq
  have e := (s.rev.iterate i) eq
  have v := s.blank a
  rw [e, s.holds b _ (by omega) (by omega)] at v
  contradiction

theorem disjoint (s : Store F init out N) : Function.Injective (slot (N := N) F init) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ eq
  change F^[i.val] (init a) = F^[j.val] (init b) at eq
  rcases lt_trichotomy i.val j.val with u|u|u
  · exact (no_overlap s a b _ _ u (by omega) eq).elim
  · have e := Fin.ext u
    subst j
    have h := s.distinct ((s.rev.iterate i.val) eq)
    rw [h]
  · exact (no_overlap s b a _ _ u (by omega) eq.symm).elim

theorem capacity [Fintype X] [Fintype A] (s : Store F init out N) :
    Fintype.card A * (N+1) ≤ Fintype.card X := by
  simpa using Fintype.card_le_of_injective _ (disjoint s)

theorem return_blank [Fintype X] [Fintype A] (s : Store F init out N)
    (tight : Fintype.card X = Fintype.card A * (N+1)) (a : A) :
    ∃ b, F^[N+1] (init a) = init b := by
  have onto := ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨disjoint s, by simp [tight]⟩).2
  obtain ⟨⟨b,i⟩,e⟩ := onto (F^[N+1] (init a))
  change F^[i.val] (init b) = F^[N+1] (init a) at e
  have decomp (j : ℕ) (hj : j ≤ N) :
      F^[N+1] (init a) = F^[j] (F^[N+1-j] (init a)) := by
    rw [← Function.iterate_add_apply, show j+(N+1-j) = N+1 by omega]
  rw [decomp i.val (by omega)] at e
  have h := (s.rev.iterate i.val) e
  by_cases v : i.val = 0
  · exact ⟨b, by simpa [v] using h.symm⟩
  have z := s.blank b
  rw [h, s.holds a _ (by omega) (by omega)] at z
  contradiction

theorem program [Fintype X] [Fintype A] (s : Store F init out N)
    (tight : Fintype.card X = Fintype.card A * (N+1)) :
    ∃ P : Equiv.Perm A, ∀ a, F^[N+1] (init a) = init (P a) := by
  choose f hf using return_blank s tight
  have hin : Function.Injective f := by
    intro a b e
    apply s.distinct
    apply s.rev.iterate (N+1)
    rw [hf, hf, e]
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hin), hf⟩

/-- Canonical form, with a freely chosen operation at the end of a block. -/
def advance (P : Equiv.Perm A) (x : A × Fin (N+1)) : A × Fin (N+1) :=
  if h : x.2.val < N then (x.1, ⟨x.2.val+1, by omega⟩) else (P x.1, 0)

def pointer (x : A × Fin (N+1)) : Option A := if x.2.val = 0 then none else some x.1

theorem reversible (P : Equiv.Perm A) : Function.Injective (advance (N := N) P) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ eq
  simp only [advance] at eq
  split_ifs at eq <;> simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_zero,
    Equiv.apply_eq_iff_eq] at eq ⊢ <;> grind

theorem stage (P : Equiv.Perm A) (a : A) (i : ℕ) (h : i ≤ N) :
    (advance (N := N) P)^[i] (a,0) = (a,⟨i,by omega⟩) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    simp [advance, show i < N by omega]

theorem realize (P : Equiv.Perm A) (N : ℕ) :
    Store (advance (N := N) P) (fun a => (a,0)) pointer N := by
  refine ⟨reversible P, fun _ _ e => congrArg Prod.fst e, fun _ => rfl, ?_⟩
  intro a i hi h
  rw [stage P a i h]
  simp [pointer, hi.ne']

theorem wrap (P : Equiv.Perm A) (N : ℕ) (a : A) :
    (advance (N := N) P)^[N+1] (a,0) = (P a,0) := by
  rw [Function.iterate_succ_apply', stage P a N le_rfl]
  simp [advance]

theorem intertwine (P : Equiv.Perm A)
    (h : ∀ a, F^[N+1] (init a) = init (P a)) (x : A × Fin (N+1)) :
    F (slot F init x) = slot F init (advance P x) := by
  rcases x with ⟨a,i⟩
  simp only [advance, slot]
  split
  · exact (Function.iterate_succ_apply' F i.val (init a)).symm
  · have e : i.val = N := by omega
    simpa [e, Function.iterate_succ_apply'] using h a

theorem normal_form [Fintype X] [Fintype A] (s : Store F init out N)
    (tight : Fintype.card X = Fintype.card A * (N+1)) :
    ∃ (P : Equiv.Perm A) (E : (A × Fin (N+1)) ≃ X),
      (∀ a, E (a,0) = init a) ∧
      (∀ x, F (E x) = E (advance P x)) ∧ (∀ x, out (E x) = pointer x) := by
  obtain ⟨P,h⟩ := program s tight
  have bij := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨disjoint s, by simp [tight]⟩
  refine ⟨P, Equiv.ofBijective _ bij, fun _ => rfl, intertwine P h, ?_⟩
  rintro ⟨a,i⟩
  change out (F^[i.val] (init a)) = if i.val = 0 then none else some a
  split
  · rename_i e
    rw [e, Function.iterate_zero_apply, s.blank]
  · exact s.holds a _ (by omega) (by omega)

theorem repeated (P : Equiv.Perm A) (h : ∀ a, F^[N+1] (init a) = init (P a))
    (a : A) (k : ℕ) : F^[k*(N+1)] (init a) = init (P^[k] a) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Nat.add_comm, Function.iterate_add_apply, ih, h,
      Function.iterate_succ_apply']

open scoped Classical

/-- States outside the mandatory message-by-age blocks. -/
def spare [Fintype X] [Fintype A] (F : X → X) (init : A → X) (N : ℕ) :=
  Finset.univ \ Finset.univ.image (slot (N := N) F init)

theorem spare_count [Fintype X] [Fintype A] (s : Store F init out N) :
    (spare F init N).card = Fintype.card X - Fintype.card A*(N+1) := by
  unfold spare
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_image_of_injective _ (disjoint s)]
  simp

theorem outside [Fintype X] [Fintype A] (s : Store F init out N) (a : A)
    (miss : ∀ b, F^[N+1] (init a) ≠ init b) :
    F^[N+1] (init a) ∈ spare F init N := by
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
  intro v
  obtain ⟨⟨b,i⟩,_,e⟩ := Finset.mem_image.mp v
  change F^[i.val] (init b) = F^[N+1] (init a) at e
  by_cases z : i.val = 0
  · rw [z, Function.iterate_zero_apply] at e
    exact miss b e.symm
  have d : F^[i.val] (F^[N+1-i.val] (init a)) = F^[N+1] (init a) := by
    rw [← Function.iterate_add_apply, show i.val+(N+1-i.val) = N+1 by omega]
  have u := (s.rev.iterate i.val) (e.trans d.symm)
  have h := s.blank b
  rw [u, s.holds a _ (by omega) (by omega)] at h
  contradiction

/-- The same spare state can spoil at most one starting message per boundary. -/
theorem near_clock [Fintype X] [Fintype A] (s : Store F init out N) (k : ℕ) :
    ∃ exceptions : Finset A,
      exceptions.card ≤ k*(Fintype.card X - Fintype.card A*(N+1)) ∧
      ∀ a ∉ exceptions, ∀ j ≤ k, ∃ b, F^[j*(N+1)] (init a) = init b := by
  let atBlock := fun (j : ℕ) (a : A) => F^[j*(N+1)] (init a)
  let bad := fun j => Finset.univ.filter (fun a => atBlock (j+1) a ∈ spare F init N)
  refine ⟨(Finset.range k).biUnion bad, ?_, ?_⟩
  · apply le_trans Finset.card_biUnion_le
    rw [← spare_count s]
    have e (j : ℕ) : (bad j).card ≤ (spare F init N).card := by
      apply Finset.card_le_card_of_injOn (atBlock (j+1))
      · exact fun _ h => (Finset.mem_filter.mp h).2
      exact ((s.rev.iterate ((j+1)*(N+1))).comp s.distinct).injOn
    simpa using Finset.sum_le_sum (s := Finset.range k) (fun j _ => e j)
  intro a ha j hj
  induction j with
  | zero => exact ⟨a, by simp⟩
  | succ j ih =>
    obtain ⟨b,hb⟩ := ih (by omega)
    have e : atBlock (j+1) a = F^[N+1] (init b) := by
      unfold atBlock
      rw [Nat.succ_mul, Nat.add_comm, Function.iterate_add_apply, hb]
    change ∃ c, atBlock (j+1) a = init c
    rw [e]
    by_contra! miss
    apply ha
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.symm ▸ outside s b miss⟩⟩


/-- The phase can be decoded from the internal state alone. -/
theorem clock [Fintype X] [Fintype A] (s : Store F init out N)
    (tight : Fintype.card X = Fintype.card A * (N+1)) :
    ∃ phase : X → Fin (N+1), (∀ x, out x = none ↔ (phase x).val = 0) ∧
      ∀ x, (phase (F x)).val = ((phase x).val+1) % (N+1) := by
  obtain ⟨P,E,_,step,read⟩ := normal_form s tight
  refine ⟨fun x => (E.symm x).2, ?_, ?_⟩
  · intro x
    obtain ⟨y,rfl⟩ := E.surjective x
    simp only [read, E.symm_apply_apply]
    simp [pointer]
  · intro x
    obtain ⟨y,rfl⟩ := E.surjective x
    simp only [step, E.symm_apply_apply]
    unfold advance
    split
    · exact (Nat.mod_eq_of_lt (by omega : y.2.val+1 < N+1)).symm
    · have h : y.2.val+1 = N+1 := by omega
      simp [h]

end
end DeepThought.PortTour
