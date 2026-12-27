import EventPhase

/-! The minimum state count for one autonomous reversible device realising
a family of finite records, with a distinct preparation for each row. -/
namespace DeepThought.RecordFit
open Function Finset DeepThought.EventPhase
open scoped Classical
noncomputable section

variable {A B S : Type} (w : A → ℕ → B) (h : ℕ)

-- h is the last prescribed age. d is the number of intermediate
-- states on a segment, so the next preparation occurs at age d+1.
def Fits (x y : A) (d : ℕ) : Prop :=
  ∀ j, d+1+j ≤ h → w x (d+1+j) = w y j

theorem possible (x y : A) : ∃ d, Fits w h x y d :=
  ⟨h,fun _ le => by omega⟩

def gap (x y : A) := Nat.find (possible w h x y)

theorem compatible (x y : A) : Fits w h x y (gap w h x y) :=
  Nat.find_spec (possible w h x y)

theorem shortest {x y : A} {d : ℕ} (e : Fits w h x y d) : gap w h x y ≤ d :=
  Nat.find_min' (possible w h x y) e

structure Run (S : Type) where
  tick : Equiv.Perm S
  seed : A → S
  distinct : Injective seed
  read : S → B
  ok : ∀ x i, i ≤ h → read (tick^[i] (seed x)) = w x i

variable {w h} (D : Run w h S) [Fintype S]

theorem returns (x : A) : ∃ d : ℕ, ∃ y, D.tick^[d+1] (D.seed x) = D.seed y := by
  have pos := orderOf_pos D.tick
  refine ⟨orderOf D.tick - 1,x,?_⟩
  rw [Nat.sub_add_cancel pos,← Equiv.Perm.coe_pow,pow_orderOf_eq_one]
  rfl

def wait (x : A) := Nat.find (returns D x)
def successor (x : A) := Classical.choose (Nat.find_spec (returns D x))

theorem arrive (x : A) : D.tick^[wait D x+1] (D.seed x) = D.seed (successor D x) :=
  Classical.choose_spec (Nat.find_spec (returns D x))

theorem first (x y : A) {d : ℕ} (e : D.tick^[d+1] (D.seed x) = D.seed y) :
    wait D x ≤ d := Nat.find_min' (returns D x) ⟨y,e⟩

-- Two segments cannot meet in their interiors, or at two right
-- endpoints reached after different travel times.
theorem ordered (x y : A) (i j : ℕ) (cap : j ≤ wait D y + 1)
    (e : D.tick^[i] (D.seed x) = D.tick^[j] (D.seed y)) (lt : i < j) :
    i = 0 ∧ j = wait D y + 1 := by
  have a : D.tick^[(j-i-1)+1] (D.seed y) = D.seed x := by
    apply D.tick.injective.iterate i
    rw [← iterate_add_apply,show i+(j-i-1+1) = j by omega,e]
  have := first D y x a
  omega

theorem successor_injective : Injective (successor D) := by
  intro x y e
  have eq := (arrive D x).trans ((congrArg D.seed e).trans (arrive D y).symm)
  have same : wait D x + 1 = wait D y + 1 := by
    rcases lt_trichotomy (wait D x + 1) (wait D y + 1) with l | a | r
    · have := ordered D x y _ _ le_rfl eq l; omega
    · exact a
    · have := ordered D y x _ _ le_rfl eq.symm r; omega
  rw [same] at eq
  exact D.distinct (D.tick.injective.iterate _ eq)

theorem overlap (x : A) : Fits w h x (successor D x) (wait D x) := by
  intro j le
  rw [← D.ok x _ le,← D.ok _ j (by omega),Nat.add_comm,iterate_add_apply,arrive]

def visit (s : State (wait D)) := D.tick^[s.val.2] (D.seed s.val.1)

theorem disjoint : Injective (visit D) := by
  rintro ⟨⟨x,i⟩,hi⟩ ⟨⟨y,j⟩,hj⟩ e
  change i ≤ wait D x at hi
  change j ≤ wait D y at hj
  change D.tick^[i] (D.seed x) = D.tick^[j] (D.seed y) at e
  rcases lt_trichotomy i j with a | a | a
  · have := ordered D x y i j (by omega) e a; omega
  · subst j
    exact Subtype.ext (Prod.ext (D.distinct (D.tick.injective.iterate i e)) rfl)
  · have := ordered D y x j i (by omega) e.symm a; omega

def coords (r : A → ℕ) : State r ≃ (Σ x, Fin (r x + 1)) where
  toFun p := ⟨p.val.1,p.val.2,Nat.lt_succ_of_le p.property⟩
  invFun p := ⟨(p.1,p.2.val),Nat.le_of_lt_succ p.2.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype A]

instance states (r : A → ℕ) : Fintype (State r) :=
  Fintype.ofEquiv _ (coords r).symm

theorem size (r : A → ℕ) : Fintype.card (State r) = ∑ x, (r x + 1) := by
  simp only [Fintype.card_congr (coords r), Fintype.card_sigma, Fintype.card_fin]

def links : Equiv.Perm A :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (successor_injective D))

variable (w h)

def bill (g : Equiv.Perm A) := ∑ x, (gap w h x (g x) + 1)
theorem available : ∃ n, ∃ g, bill w h g = n := ⟨_,1,rfl⟩
def minimum := Nat.find (available w h)

theorem best : ∃ g, bill w h g = minimum w h := Nat.find_spec (available w h)
theorem compare (g : Equiv.Perm A) : minimum w h ≤ bill w h g :=
  Nat.find_min' (available w h) ⟨g,rfl⟩

variable {w h}

theorem route_bound : bill w h (links D) ≤ Fintype.card (State (wait D)) := by
  rw [size]
  exact sum_le_sum fun x _ => Nat.add_le_add_right (shortest w h (overlap D x)) 1

include D in
theorem lower : minimum w h ≤ Fintype.card S :=
  (compare w h (links D)).trans
    ((route_bound D).trans (Fintype.card_le_of_injective _ (disjoint D)))

-- At equality each edge takes the least compatible time, and every
-- internal state lies on the segments between preparations.
theorem tight (eq : Fintype.card S = minimum w h) :
    bill w h (links D) = minimum w h ∧ Bijective (visit D) ∧
      ∀ x, wait D x = gap w h x (links D x) := by
  have a := compare w h (links D)
  have b := route_bound D
  have c := Fintype.card_le_of_injective _ (disjoint D)
  have u : Fintype.card (State (wait D)) = minimum w h := by omega
  refine ⟨by omega,(Fintype.bijective_iff_injective_and_card _).mpr
    ⟨disjoint D,u.trans eq.symm⟩,?_⟩
  have l (x : A) : gap w h x (links D x) ≤ wait D x := shortest w h (overlap D x)
  intro x
  apply le_antisymm _ (l x)
  by_contra! lt
  have strict : bill w h (links D) < Fintype.card (State (wait D)) := by
    rw [size]
    exact sum_lt_sum (fun y _ => Nat.add_le_add_right (l y) 1)
      ⟨x,mem_univ _,Nat.add_lt_add_right lt 1⟩
  omega

theorem conjugate (s : State (wait D)) :
    visit D (motion (links D) (wait D) s) = D.tick (visit D s) := by
  rcases s with ⟨⟨x,i⟩,hi⟩
  change i ≤ wait D x at hi
  by_cases l : i < wait D x
  · simp [motion,advance,l,visit,iterate_succ_apply']
  · have e : i = wait D x := by omega
    subst i
    have a := arrive D x
    rw [iterate_succ_apply'] at a
    simp [motion,advance,visit,start,a,links]

variable (w h)

def delay (g : Equiv.Perm A) (x : A) := gap w h x (g x)

omit [Fintype A] in
theorem within (g : Equiv.Perm A) (r : A → ℕ) (x : A) (i : ℕ) (l : i ≤ r x) :
    (motion g r)^[i] (start r x) = ⟨(x,i),l⟩ := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [iterate_succ_apply',ih (by omega)]
    have a : i < r x := l
    simp [motion,advance,a]

omit [Fintype A] in
theorem jump (g : Equiv.Perm A) (r : A → ℕ) (x : A) :
    (motion g r)^[r x+1] (start r x) = start r (g x) := by
  rw [iterate_succ_apply',within g r x _ le_rfl]
  simp [motion,advance]

def readAt (r : A → ℕ) (s : State r) := w s.val.1 s.val.2

-- Records can overlap across many consecutive links. Shortening the
-- remaining horizon handles all of them at once.
omit [Fintype A] in
theorem repeats (g : Equiv.Perm A) (r : A → ℕ) (fits : ∀ x, Fits w h x (g x) (r x))
    (x : A) (i : ℕ) (hi : i ≤ h) :
    readAt w r ((motion g r)^[i] (start r x)) =
      w x i := by
  induction i using Nat.strong_induction_on generalizing x with
  | ind i ih =>
    by_cases l : i ≤ r x
    · rw [within _ _ _ _ l]; rfl
    let j := i - (r x + 1)
    have e : i = r x + 1 + j := by unfold j; omega
    have bound : r x + 1 + j ≤ h := e ▸ hi
    have con := fits x j bound
    have q := ih j (by omega) (g x) (by omega)
    rw [e,Nat.add_comm,iterate_add_apply,jump,q]
    rw [Nat.add_comm j]; exact con.symm

def schedule (g : Equiv.Perm A) (r : A → ℕ) (fits : ∀ x, Fits w h x (g x) (r x)) :
    Run w h (State r) where
  tick := motion g r
  seed := start _
  distinct := fun _ _ e => congrArg (fun s => s.val.1) e
  read := readAt w _
  ok := repeats w h g r fits

def build (g : Equiv.Perm A) : Run w h (State (delay w h g)) :=
  schedule w h g (delay w h g) (fun x => compatible w h x (g x))

theorem attained : ∃ (Q : Type) (_ : Fintype Q), Nonempty (Run w h Q) ∧
    Fintype.card Q = minimum w h := by
  obtain ⟨g,hg⟩ := best w h
  refine ⟨State (delay w h g),inferInstance,⟨build w h g⟩,?_⟩
  rw [size]; exact hg

end
end DeepThought.RecordFit
