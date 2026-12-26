import PeakMemory
namespace DeepThought.PeakCapacity
open DeepThought.PeakMemory Finset
noncomputable section

-- Preserve all transitions whose endpoints both belong to the finite store.
theorem completion {S : Type} (T : Finset S) (f : S → S) (hf : Function.Injective f) :
    ∃ p : Equiv.Perm ↥T, ∀ x : ↥T, f x ∈ T → (p x).val = f x := by
  classical
  let A := {x : ↥T // f x ∈ T}
  let i : A → ↥T := fun x => x.val
  let j : A → ↥T := fun x => ⟨f x.val,x.property⟩
  have hi : Function.Injective i := fun _ _ h => Subtype.ext h
  have hj : Function.Injective j := fun _ _ h =>
    Subtype.ext (Subtype.ext (hf (congrArg Subtype.val h)))
  let e := (Equiv.ofInjective i hi).symm.trans (Equiv.ofInjective j hj)
  refine ⟨e.extendSubtype,fun x h => ?_⟩
  let y : A := ⟨x,h⟩
  have t : x ∈ Set.range i := ⟨y,rfl⟩
  rw [Equiv.extendSubtype_apply_of_mem e _ t]
  change ((Equiv.ofInjective j hj) ((Equiv.ofInjective i hi).symm
    ((Equiv.ofInjective i hi) y))).val.val = _
  rw [Equiv.symm_apply_apply]
  rfl

variable {S : Type} [DecidableEq S] {u d : S → S} {s : S}

theorem nested (fixed : u s = s) {n m : ℕ} (le : n ≤ m) :
    (reach u d s n).1 ⊆ (reach u d s m).1 ∧
    (reach u d s n).2 ⊆ (reach u d s m).2 := by
  have step (k : ℕ) : (reach u d s k).1 ⊆ (reach u d s (k+1)).1 ∧
      (reach u d s k).2 ⊆ (reach u d s (k+1)).2 := by
    induction k with
    | zero => simp [reach,fixed]
    | succ k ih =>
      exact ⟨image_mono u (union_subset_union ih.1 ih.2),image_mono d ih.1⟩
  induction le with
  | refl => exact ⟨Subset.rfl,Subset.rfl⟩
  | step h ih => exact ⟨ih.1.trans (step _).1,ih.2.trans (step _).2⟩

def store (u d : S → S) (s : S) (n : ℕ) :=
  (reach u d s n).1 ∪ (reach u d s n).2

theorem finite_model {N : ℕ} {pulse : S → Bool}
    (h : Exact u d s pulse N) (fixed : u s = s)
    (hu : Function.Injective u) (hd : Function.Injective d) :
    ∃ (U D : Equiv.Perm ↥(store u d s N)) (start : ↥(store u d s N)),
      Exact U D start (fun x => pulse x.val) N := by
  let T := store u d s N
  have incl (n : ℕ) (le : n ≤ N) : store u d s n ⊆ T := by
    obtain ⟨a,b⟩ := nested (d := d) fixed le
    exact union_subset_union a b
  let start : ↥T := ⟨s,incl 0 (Nat.zero_le N) (by simp [store,reach])⟩
  obtain ⟨U,up⟩ := completion T u hu
  obtain ⟨D,down⟩ := completion T d hd
  have sim (n : ℕ) (le : n ≤ N) :
      (∀ x ∈ (reach U D start n).1, x.val ∈ (reach u d s n).1) ∧
      (∀ x ∈ (reach U D start n).2, x.val ∈ (reach u d s n).2) := by
    induction n with
    | zero => simp [reach,start]
    | succ n ih =>
      obtain ⟨a,b⟩ := ih (by omega)
      constructor
      · intro y hy
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
        have m : x.val ∈ store u d s n :=
          mem_union.mpr ((mem_union.mp hx).imp (a x) (b x))
        have t : u x.val ∈ (reach u d s (n+1)).1 := mem_image_of_mem u m
        rw [up x (incl _ le (mem_union_left _ t))]
        exact t
      · intro y hy
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
        have t : d x.val ∈ (reach u d s (n+1)).2 := mem_image_of_mem d (a x hx)
        rw [down x (incl _ le (mem_union_right _ t))]
        exact t
  refine ⟨U,D,start,fun n le => ?_⟩
  obtain ⟨a,b⟩ := sim n le
  exact ⟨fun x hx => (h n le).1 _ (a x hx),fun x hx => (h n le).2 _ (b x hx)⟩

def upCode (x : ℕ) := 2*x
def downCode (x : ℕ) := 2*x+1
def readCode (x : ℕ) := decide (x % 2 = 0)

theorem binary (N : ℕ) : Exact upCode downCode 0 readCode N := by
  intro n _
  cases n with
  | zero => simp [reach,readCode]
  | succ n =>
    constructor
    · intro y hy
      obtain ⟨x,_,rfl⟩ := mem_image.mp hy
      simp [readCode,upCode]
    · intro y hy
      obtain ⟨x,_,rfl⟩ := mem_image.mp hy
      simp [readCode,downCode,Nat.add_mod]

def possible (N m : ℕ) := ∃ T : Finset ℕ, T.card = m ∧
  ∃ (U D : Equiv.Perm ↥T) (s : ↥T) (p : ↥T → Bool), Exact U D s p N

theorem attained (N : ℕ) : possible N (Nat.fib (N+2)) := by
  have u : Function.Injective upCode := by unfold Function.Injective upCode; intros; omega
  have d : Function.Injective downCode := by unfold Function.Injective downCode; intros; omega
  have h := binary N
  obtain ⟨U,D,start,e⟩ := finite_model h rfl u d
  refine ⟨store upCode downCode 0 N,?_,U,D,start,_,e⟩
  obtain ⟨a,b⟩ := sizes h u d N le_rfl
  unfold store
  rw [card_union_of_disjoint (separate h le_rfl),a,b,add_comm,Nat.fib_add_two]

theorem minimum (N : ℕ) : IsLeast {m | possible N m} (Nat.fib (N+2)) := by
  refine ⟨attained N,?_⟩
  rintro m ⟨T,rfl,U,D,s,p,h⟩
  simpa using capacity h U.injective D.injective

end
end DeepThought.PeakCapacity
