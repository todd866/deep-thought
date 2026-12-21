import Mathlib
namespace DeepThought.ClipSurgery
open scoped Classical
noncomputable section

variable {X : Type*} {C : X → Prop} {n : ℕ} {p q : Equiv.Perm X}

def Same (C : X → Prop) (n : ℕ) (p q : Equiv.Perm X) :=
  ∀ x i, i ≤ n → (C (p^[i] x) ↔ C (q^[i] x))

def Clean (C : X → Prop) (n : ℕ) (p : Equiv.Perm X) (x : X) :=
  ∀ i, i ≤ n → C (p^[i] x)

def Edge (C : X → Prop) (n : ℕ) (p : Equiv.Perm X) (x : X) :=
  (∀ i, i < n → C (p^[i] x)) ∧ ¬ C (p^[n] x)

def Forever (C : X → Prop) (p : Equiv.Perm X) (x : X) :=
  ∀ i : ℕ, C (p^[i] x)

def cut (p : Equiv.Perm X) (a b : X) := p.trans (Equiv.swap a b)

theorem chain {r : Equiv.Perm X} (u : Same C n p q) (v : Same C n q r) :
    Same C n p r := fun x i hi => (u x i hi).trans (v x i hi)

theorem splice {a b : X} (u : ∀ i, i < n → C (p^[i] a))
    (v : ∀ i, i < n → C (p^[i] b)) : Same C n p (cut p a b) := by
  intro x i
  induction i generalizing x with
  | zero => exact fun _ => Iff.rfl
  | succ i ih =>
    intro hi
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply (cut p a b)]
    refine Iff.trans ?_ (ih _ (by omega))
    change C (p^[i] (p x)) ↔ C (p^[i] (Equiv.swap a b (p x)))
    by_cases ha : p x = a
    · rw [ha, Equiv.swap_apply_left]
      exact iff_of_true (u i hi) (v i hi)
    by_cases hb : p x = b
    · rw [hb, Equiv.swap_apply_right]
      exact iff_of_true (v i hi) (u i hi)
    rw [Equiv.swap_apply_of_ne_of_ne ha hb]

theorem freeze (s : Finset X) (ok : ∀ x ∈ s, Clean C n p x) :
    ∃ r, Same C n p r ∧ ∀ x ∈ s, r x = x := by
  induction s using Finset.induction_on with
  | empty => exact ⟨p,fun _ _ _ => Iff.rfl,by simp⟩
  | @insert a s fresh ih =>
    obtain ⟨r,h,f⟩ := ih (fun x hx => ok x (Finset.mem_insert_of_mem hx))
    have g : Clean C n r a :=
      fun i hi => (h a i hi).mp (ok a (Finset.mem_insert_self ..) i hi)
    refine ⟨cut r a (r a), chain h (splice (fun i hi => g i hi.le) ?_), ?_⟩
    · intro i hi
      rw [← Function.iterate_succ_apply]
      exact g _ hi
    intro x hx
    change Equiv.swap a (r a) (r x) = x
    rcases Finset.mem_insert.mp hx with rfl | old
    · exact Equiv.swap_apply_right ..
    have ne : x ≠ a := fun e => fresh (e ▸ old)
    rw [Equiv.swap_apply_of_ne_of_ne (by rwa [f x old]) (r.injective.ne ne), f x old]

theorem stays {x : X} (f : Forever C p x) : Forever C p (p x) := by
  intro i
  rw [← Function.iterate_succ_apply]
  exact f _

theorem fixed {x : X} (e : p x = x) (c : C x) : Forever C p x := by
  intro i
  rwa [Function.iterate_fixed e]

/-- All clean phases can remain correct forever, preserving every starting clip. -/
theorem maximum [Fintype X] (C : X → Prop) (n : ℕ) (p : Equiv.Perm X) :
    ∃ r, Same C n p r ∧ ∀ x, Forever C r x ↔ Clean C n p x := by
  obtain ⟨r,h,f⟩ := freeze (Finset.univ.filter (Clean C n p))
    (fun _ hx => (Finset.mem_filter.mp hx).2)
  refine ⟨r,h,fun x => ⟨fun g i hi => (h x i hi).mpr (g i), fun g => ?_⟩⟩
  exact fixed (f x (by simp [g])) (g 0 (Nat.zero_le _))

theorem forced (none : ¬ ∃ x, Edge C n p x) {x : X} (g : Clean C n p x) :
    Forever C p x := by
  have step (y : X) (a : Clean C n p y) : Clean C n p (p y) := by
    have b (i : ℕ) (hi : i < n) : C (p^[i] (p y)) := by
      rw [← Function.iterate_succ_apply]
      exact a _ hi
    intro i hi
    rcases hi.eq_or_lt with rfl | lt
    · exact by_contra fun e => none ⟨p y,b,e⟩
    exact b i lt
  intro i
  suffices Clean C n p (p^[i] x) from this 0 (Nat.zero_le _)
  induction i with
  | zero => exact g
  | succ i ih => rw [Function.iterate_succ_apply']; exact step _ ih

theorem edge_same {x : X} (e : Edge C n p x) (h : Same C n p q) : Edge C n q x :=
  ⟨fun i hi => (h x i hi.le).mp (e.1 i hi), fun a => e.2 ((h x n le_rfl).mpr a)⟩

/-- Splice one fixed clean phase immediately before a known failure window. -/
theorem release {a b : X} (fa : p a = a) (ca : C a) (eb : Edge C n p b) :
    Same C n p (cut p a b) ∧
    (∀ x, Forever C (cut p a b) x → Forever C p x ∧ x ≠ a) ∧
    (∀ x, p x = x → C x → x ≠ a → cut p a b x = x) := by
  have h : Same C n p (cut p a b) := splice (fun i _ => fixed fa ca i) eb.1
  have no : ¬ Forever C (cut p a b) b := fun u => (edge_same eb h).2 (u n)
  have atA : cut p a b a = b := by
    change Equiv.swap a b (p a) = b
    rw [fa, Equiv.swap_apply_left]
  have avoid (x : X) (u : Forever C (cut p a b) x) : x ≠ a := by
    rintro rfl
    have v := stays u
    rw [atA] at v
    exact no v
  refine ⟨h,?_,?_⟩
  · intro x u
    refine ⟨?_,avoid x u⟩
    intro i
    suffices Forever C (cut p a b) (p^[i] x) from this 0
    induction i with
    | zero => exact u
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      have v := stays ih
      have z : cut p a b (p^[i] x) ≠ b := by
        intro e
        rw [e] at v
        exact no v
      have swap : Equiv.swap a b (cut p a b (p^[i] x)) = p (p^[i] x) :=
        DFunLike.congr_fun (Equiv.swap_swap a b) (p (p^[i] x))
      rw [Equiv.swap_apply_of_ne_of_ne (avoid _ v) z] at swap
      rwa [← swap]
  · intro x fx cx ne
    have nb : x ≠ b := by
      rintro rfl
      exact eb.2 (fixed fx cx n)
    change Equiv.swap a b (p x) = x
    rw [fx, Equiv.swap_apply_of_ne_of_ne ne nb]

theorem select [Fintype X] {b : X} (eb : Edge C n p b) (keep : X → Prop)
    (ok : ∀ x, keep x → Clean C n p x) :
    ∃ r, Same C n p r ∧ ∀ x, Forever C r x ↔ keep x := by
  have build (s : Finset X) (sub : ∀ x ∈ s, Clean C n p x) :
      ∃ r, Same C n p r ∧
        (∀ x, Forever C r x → x ∉ s) ∧
        (∀ x, Clean C n p x → x ∉ s → r x = x) := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨r,h,f⟩ := freeze (Finset.univ.filter (Clean C n p))
        (fun _ hx => (Finset.mem_filter.mp hx).2)
      exact ⟨r,h,by simp,fun x g _ => f x (by simp [g])⟩
    | @insert a s fresh ih =>
      obtain ⟨r,h,u,f⟩ := ih (fun x hx => sub x (Finset.mem_insert_of_mem hx))
      have g := sub a (Finset.mem_insert_self ..)
      obtain ⟨j,v,w⟩ := release (f a g fresh) (g 0 (Nat.zero_le _)) (edge_same eb h)
      refine ⟨cut r a b,chain h j,?_,?_⟩
      · intro x xh
        simp only [Finset.mem_insert, not_or]
        exact ⟨(v x xh).2,u x (v x xh).1⟩
      · intro x gx hx
        simp only [Finset.mem_insert, not_or] at hx
        obtain ⟨ne,old⟩ := hx
        exact w x (f x gx old) (gx 0 (Nat.zero_le _)) ne
  obtain ⟨r,h,u,f⟩ := build (Finset.univ.filter (fun x => Clean C n p x ∧ ¬keep x))
    (fun _ hx => (Finset.mem_filter.mp hx).2.1)
  refine ⟨r,h,fun x => ⟨?_,?_⟩⟩
  · intro v
    by_contra no
    exact u x v (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun i hi => (h x i hi).mpr (v i),no⟩)
  · intro k
    exact fixed (f x (ok x k) (by simp [k])) (ok x k 0 (Nat.zero_le _))

open MeasureTheory
section Stationary
variable [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {F : X → X} {G : Set X}

def block (F : X → X) (G : Set X) : ℕ → Set X
  | 0 => Set.univ
  | j+1 => G ∩ F ⁻¹' block F G j

def start (F : X → X) (G : Set X) (j : ℕ) := (F ⁻¹' block F G j) \ G

omit [MeasurableSpace X] in
theorem nested (F : X → X) (G : Set X) {i j : ℕ} (h : i ≤ j) :
    block F G j ⊆ block F G i := by
  induction i generalizing j with
  | zero => exact Set.subset_univ _
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j => exact Set.inter_subset_inter_right _ (Set.preimage_mono (ih (by omega)))

variable (stat : MeasurePreserving F μ μ) (mg : MeasurableSet G)
include stat mg

theorem loss (j : ℕ) :
    μ.real (start F G j) = μ.real (block F G j) - μ.real (block F G (j+1)) := by
  have meas : MeasurableSet (block F G j) := by
    induction j with
    | zero => exact MeasurableSet.univ
    | succ j ih => exact mg.inter (stat.measurable ih)
  have eq : μ.real (F ⁻¹' block F G j) = μ.real (block F G j) := by
    simp only [measureReal_def, stat.measure_preimage meas.nullMeasurableSet]
  have h := measureReal_inter_add_sdiff (μ := μ) (s := F ⁻¹' block F G j) mg
  rw [Set.inter_comm,eq] at h
  unfold start
  rw [block]
  linarith

theorem retention (N : ℕ) :
    (N : ℝ) * μ.real (start F G N) + μ.real (block F G (N+1)) ≤ μ.real G := by
  have aux (j : ℕ) (hj : j ≤ N) :
      (j : ℝ) * μ.real (start F G N) + μ.real (block F G (j+1)) ≤ μ.real G := by
    induction j with
    | zero => simp [block]
    | succ j ih =>
      have sub : start F G N ⊆ start F G (j+1) :=
        fun _ hx => ⟨nested F G hj hx.1,hx.2⟩
      have h := measureReal_mono (μ := μ) sub (measure_ne_top _ _)
      rw [loss stat mg (j+1)] at h
      push_cast
      linarith [ih (by omega)]
  exact aux N le_rfl

theorem permanent_entry :
    μ.real {x | x ∉ G ∧ ∀ i : ℕ, F^[i+1] x ∈ G} = 0 := by
  let D := {x | x ∉ G ∧ ∀ i : ℕ, F^[i+1] x ∈ G}
  have all (y : X) (h : ∀ i : ℕ, F^[i] y ∈ G) (N : ℕ) : y ∈ block F G N := by
    induction N generalizing y with
    | zero => exact Set.mem_univ _
    | succ N ih =>
      refine ⟨h 0, ih _ (fun i => ?_)⟩
      rw [← Function.iterate_succ_apply]
      exact h _
  refine le_antisymm ?_ measureReal_nonneg
  by_contra! pos
  change 0 < μ.real D at pos
  obtain ⟨N,hN⟩ := exists_nat_gt (μ.real G / μ.real D)
  have sub : D ⊆ start F G N := by
    intro x hx
    exact ⟨all (F x) (fun i => by rw [← Function.iterate_succ_apply]; exact hx.2 i) N,hx.1⟩
  have l := mul_le_mul_of_nonneg_left (measureReal_mono (μ := μ) sub (measure_ne_top _ _))
    (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have b := retention stat mg N
  have a : 0 ≤ μ.real (block F G (N+1)) := measureReal_nonneg
  linarith [(div_lt_iff₀ pos).mp hN]
end Stationary

end
end DeepThought.ClipSurgery
