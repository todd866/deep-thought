import Mathlib
namespace DeepThought.SharedOffset
noncomputable section
variable {U V M : Type*} [AddCommGroup V] (A : U → V) (D : AddSubgroup V)

def label (a : U) : V ⧸ D := QuotientAddGroup.mk (A a)
def paths := Set.range (label A D)
def possible := Set.range (fun p : U × D => A p.1 + p.2.val)

theorem indistinguishable (a b : U) :
    label A D a = label A D b ↔ ∃ d : D, A a + d.val = A b := by
  rw [label,label,QuotientAddGroup.eq]
  constructor
  · intro h; exact ⟨⟨_,h⟩,add_neg_cancel_left _ _⟩
  rintro ⟨d,h⟩
  rw [← h,neg_add_cancel_left]
  exact d.property

theorem invariant (a : U) (d : D) :
    (QuotientAddGroup.mk (A a + d.val) : V ⧸ D) = label A D a := by
  symm
  rw [label,QuotientAddGroup.eq,neg_add_cancel_left]
  exact d.property

theorem bound [Finite V] (send : M → U) (read : V → M)
    (secure : ∀ m (d : D), read (A (send m) + d.val) = m) :
    Nat.card M ≤ Nat.card (paths A D) := by
  let f : M → paths A D := fun m => ⟨label A D (send m),send m,rfl⟩
  apply Nat.card_le_card_of_injective f
  intro m l eq
  obtain ⟨d,z⟩ := (indistinguishable A D (send m) (send l)).mp (congrArg Subtype.val eq)
  have h := secure m d
  rw [z] at h
  exact h.symm.trans (by simpa using secure l 0)

def chooseRoute (p : paths A D) : U := Classical.choose p.property

theorem attain (p : paths A D) (d : D) :
    (QuotientAddGroup.mk (A (chooseRoute A D p) + d.val) : V ⧸ D) = p.val := by
  rw [invariant]
  exact Classical.choose_spec p.property

def combine (p : paths A D × D) : possible A D :=
  ⟨A (chooseRoute A D p.1) + p.2.val, (chooseRoute A D p.1,p.2), rfl⟩

theorem decomposition : Function.Bijective (combine A D) := by
  constructor
  · rintro ⟨p,d⟩ ⟨q,e⟩ eq
    have h : A (chooseRoute A D p) + d.val = A (chooseRoute A D q) + e.val :=
      congrArg Subtype.val eq
    have pq : p = q := by
      apply Subtype.ext
      rw [← attain A D p d,← attain A D q e,h]
    subst q
    exact Prod.ext rfl (Subtype.ext (add_left_cancel h))
  rintro ⟨_,⟨⟨a,d⟩,rfl⟩⟩
  let p : paths A D := ⟨label A D a,a,rfl⟩
  have eq : label A D (chooseRoute A D p) = label A D a := Classical.choose_spec p.property
  obtain ⟨e,h⟩ := (indistinguishable A D _ _).mp eq
  refine ⟨(p,e+d),Subtype.ext ?_⟩
  change A (chooseRoute A D p) + (e.val + d.val) = A a + d.val
  rw [← add_assoc,h]

theorem count : Nat.card (possible A D) = Nat.card (paths A D) * Nat.card D := by
  rw [← Nat.card_prod]
  exact (Nat.card_congr (Equiv.ofBijective _ (decomposition A D))).symm

variable {n : ℕ}
def shared (x : Fin (n+1) → V) (b : V) : Fin (n+1) → V := fun i => x i + b
def diff (x : Fin (n+1) → V) : Fin n → V := fun i => x i.succ - x 0

theorem reference (m : Fin n → V) (b : V) :
    diff (shared (Fin.cons 0 m) b) = m := by
  funext i; simp [diff,shared]

theorem shared_bound [Finite V] (send : M → Fin (n+1) → V)
    (read : (Fin (n+1) → V) → M)
    (secure : ∀ m b, read (shared (send m) b) = m) :
    Nat.card M ≤ Nat.card V ^ n := by
  let f := fun m => diff (send m)
  have inj : Function.Injective f := by
    intro a b h
    have eq : shared (send a) (-(send a 0)) = shared (send b) (-(send b 0)) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [shared]
      simpa [f,diff,shared,sub_eq_add_neg] using congrFun h j
    exact (secure a _).symm.trans ((congrArg read eq).trans (secure b _))
  letI := Fintype.ofFinite V
  simpa [Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective f inj

theorem fresh (send : M → V) (read : V → M) (secure : ∀ m b, read (send m + b) = m) :
    Subsingleton M := by
  have e (m : M) : read 0 = m := by simpa using secure m (-send m)
  exact ⟨fun a b => (e a).symm.trans (e b)⟩

def splitWord : (Fin (n+1) → V) ≃ V × (Fin n → V) where
  toFun x := (x 0,diff x)
  invFun p := shared (Fin.cons 0 p.2) p.1
  left_inv := by
    intro x
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [shared]
    simp [shared,diff]
  right_inv := by
    rintro ⟨a,m⟩
    apply Prod.ext
    · simp [shared]
    exact reference m a

def physical (g : Equiv.Perm (Fin n → V)) (b : V) : Equiv.Perm (Fin (n+1) → V) :=
  splitWord.trans (((Equiv.addRight b).prodCongr g).trans splitWord.symm)

theorem instruction (g : Equiv.Perm (Fin n → V)) (b : V) (x : Fin (n+1) → V) :
    diff (physical g b x) = g (diff x) :=
  reference (g (diff x)) (x 0 + b)

theorem program (l : List (Equiv.Perm (Fin n → V) × V)) (x : Fin (n+1) → V) :
    diff (l.foldl (fun y p => physical p.1 p.2 y) x) =
      (l.map Prod.fst).foldl (fun y g => g y) (diff x) := by
  induction l generalizing x with
  | nil => rfl
  | cons p l ih =>
    simp only [List.foldl_cons,List.map_cons,ih,instruction]

theorem freely_vary (x : Fin (n+1) → V) (i : Fin (n+1)) (v : V) :
    ∃ b, shared x b i = v ∧ diff (shared x b) = diff x := by
  refine ⟨-x i + v,add_neg_cancel_left _ _,?_⟩
  funext j
  simp [diff,shared]

theorem tune (g : Equiv.Perm (Fin n → V)) (x : Fin (n+1) → V)
    (i : Fin (n+1)) (v : V) : ∃ b, physical g b x i = v := by
  let z : Fin (n+1) → V := Fin.cons 0 (g (diff x))
  refine ⟨-x 0 + (-z i + v),?_⟩
  change z i + (x 0 + (-x 0 + (-z i + v))) = v
  simp

/-- A reader chooses one coordinate after each step, possibly based on past readings. -/
def canShow (pick : List V → Fin (n+1)) (past : List V) (x : Fin (n+1) → V) :
    List (Equiv.Perm (Fin n → V) × V) → List V → Prop
  | [], [] => True
  | (g,b)::l, v::vs => physical g b x (pick past) = v ∧
      canShow pick (v :: past) (physical g b x) l vs
  | _, _ => False

theorem any_history (pick : List V → Fin (n+1)) (past : List V) (x : Fin (n+1) → V)
    (gates : List (Equiv.Perm (Fin n → V))) (wanted : List V)
    (len : gates.length = wanted.length) :
    ∃ l : List (Equiv.Perm (Fin n → V) × V), l.map Prod.fst = gates ∧
      canShow pick past x l wanted ∧
      diff (l.foldl (fun y p => physical p.1 p.2 y) x) =
        gates.foldl (fun y g => g y) (diff x) := by
  induction gates generalizing past x wanted with
  | nil =>
    have h : wanted = [] := List.length_eq_zero_iff.mp len.symm
    subst wanted
    exact ⟨[],rfl,by simp [canShow],rfl⟩
  | cons g gs ih =>
    cases wanted with
    | nil => simp at len
    | cons v vs =>
      obtain ⟨b,h⟩ := tune g x (pick past) v
      obtain ⟨l,hl,ok,_⟩ := ih (v::past) (physical g b x) vs (by simpa using len)
      refine ⟨(g,b)::l,by simp [hl],?_,?_⟩
      · exact ⟨h,ok⟩
      rw [program]
      simp [hl]
end
end DeepThought.SharedOffset
