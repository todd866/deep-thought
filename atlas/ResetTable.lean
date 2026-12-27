import GoalHold
import RecordFit

/-! Every input must read z for H ticks and then return the specified
value b(x). Missing z costs H more slots than missing another value. -/
namespace DeepThought.ResetTable
open Finset DeepThought.RecordFit
open scoped Classical
noncomputable section

variable {A : Type} (b : A → A) (z : A) (H : ℕ)

def row (x : A) (i : ℕ) := if i = 0 then x else if i ≤ H then z else b x

theorem last (x : A) : row b z H x (H+1) = b x := by simp [row]
theorem blank (x : A) (i : ℕ) (p : 0 < i) (le : i ≤ H) :
    row b z H x i = z := by simp [row,p.ne',le]

theorem early (x y : A) (d : ℕ) (lt : d < H)
    (ok : Fits (row b z H) (H+1) x y d) : y = z ∧ b x = z := by
  have start := ok 0 (by omega)
  have stop := ok (H-d) (by omega)
  rw [Nat.add_zero,blank _ _ _ _ _ (by omega) (by omega)] at start
  rw [show d+1+(H-d) = H+1 by omega,last,blank _ _ _ _ _ (by omega) (by omega)] at stop
  exact ⟨by simpa [row] using start.symm,stop⟩

theorem full (x y : A) : Fits (row b z H) (H+1) x y H ↔ b x = y := by
  constructor
  · intro ok
    simpa [row] using ok 0 le_rfl
  · intro e j le
    have : j = 0 := by omega
    simp [this,row,e]

theorem immediate (x : A) (e : b x = z) :
    Fits (row b z H) (H+1) x z 0 := by
  intro j le
  by_cases a : j = 0
  · simp [row,a,e]
  rw [blank b z H z j (by omega) (by omega)]
  simp [row,e]

-- This is a lower bound on every edge arriving at y. All the
-- bounds can be realised simultaneously by choosing one preimage.
def price (y : A) :=
  if y ∈ Set.range b then (if y = z then 1 else H+1) else H+2

theorem incoming (x y : A) :
    price b z H y ≤ gap (row b z H) (H+1) x y + 1 := by
  let d := gap (row b z H) (H+1) x y
  have ok : Fits (row b z H) (H+1) x y d := compatible _ _ _ _
  change _ ≤ d + 1
  rcases lt_trichotomy d H with l | e | g
  · obtain ⟨rfl,m⟩ := early b z H x y d l ok
    have r : y ∈ Set.range b := ⟨x,m⟩
    simp [price,r]
  · rw [e] at ok
    have r : y ∈ Set.range b := ⟨x,(full b z H x y).mp ok⟩
    unfold price
    rw [ite_eq_left r]
    split <;> omega
  · unfold price
    split_ifs <;> omega

theorem chosen (x y : A) (route : y ∈ Set.range b → b x = y) :
    gap (row b z H) (H+1) x y + 1 = price b z H y := by
  refine le_antisymm ?_ (incoming b z H x y)
  unfold price
  split
  · rename_i m
    split
    · rename_i eq
      subst y
      exact Nat.add_le_add_right (shortest _ _ (immediate b z H x (route m))) 1
    · exact Nat.add_le_add_right (shortest _ _ ((full b z H x y).mpr (route m))) 1
  · have ok : Fits (row b z H) (H+1) x y (H+1) := fun _ le => by omega
    exact Nat.add_le_add_right (shortest _ _ ok) 1

variable [Fintype A]

theorem sum_price :
    minimum (row b z H) (H+1) = ∑ y, price b z H y := by
  apply le_antisymm
  · obtain ⟨g,hg⟩ := GoalHold.routing b
    apply (RecordFit.compare _ _ g).trans
    rw [← Equiv.sum_comp g (price b z H)]
    exact sum_le_sum fun x _ => (chosen b z H x (g x) (hg x)).le
  · obtain ⟨g,hg⟩ := best (row b z H) (H+1)
    rw [← hg,← Equiv.sum_comp g (price b z H)]
    exact sum_le_sum fun x _ => incoming b z H x (g x)

theorem total :
    minimum (row b z H) (H+1) + (if z ∈ Set.range b then H else 0) =
      Fintype.card A * (H+1) + Fintype.card (GoalHold.Missing b) := by
  have term (y : A) :
      price b z H y + (if y = z then (if z ∈ Set.range b then H else 0) else 0) =
        H+1 + (if y ∉ Set.range b then 1 else 0) := by
    by_cases e : y = z
    · subst y; unfold price; split_ifs <;> simp_all; omega
    · by_cases m : y ∈ Set.range b <;> simp [price,m,e]
  have total := sum_congr (s₁ := univ) rfl (fun y _ => term y)
  rw [sum_price]
  simpa [sum_add_distrib,GoalHold.Missing,Fintype.card_subtype] using total

variable {A' : Type} {b z H} (D : Run (row b z H) (H+1) A')

def stateAt (p : A × Fin (H+1)) := D.tick^[p.2.val] (D.seed p.1)

-- A shared nonblank finish separates all earlier ages. Continuing
-- from equal states for the same duration cannot yield two readings.
omit [Fintype A] in
theorem separate (missing : z ∉ Set.range b) (x y : A) (i j : ℕ)
    (lt : i < j) (le : j ≤ H) :
    D.tick^[i] (D.seed x) ≠ D.tick^[j] (D.seed y) := by
  intro e
  let t := H+1-j
  have a := congrArg (fun s => D.read (D.tick^[t] s)) e
  change D.read (D.tick^[t] (D.tick^[i] (D.seed x))) =
    D.read (D.tick^[t] (D.tick^[j] (D.seed y))) at a
  have e1 : t+j = H+1 := by unfold t; omega
  have e2 : 0 < t+i := by unfold t; omega
  have e3 : t+i ≤ H := by omega
  rw [← Function.iterate_add_apply,← Function.iterate_add_apply,e1,
    D.ok x _ (by omega),D.ok y _ le_rfl,blank b z H _ _ e2 e3,last] at a
  exact missing ⟨y,a.symm⟩

omit [Fintype A] in
theorem joint_memory (missing : z ∉ Set.range b) :
    Function.Injective (stateAt D) := by
  rintro ⟨x,i⟩ ⟨y,j⟩ e
  change D.tick^[i.val] (D.seed x) = D.tick^[j.val] (D.seed y) at e
  rcases lt_trichotomy i.val j.val with l | a | g
  · exact (separate D missing x y _ _ l (Nat.le_of_lt_succ j.isLt) e).elim
  · rw [a] at e
    exact Prod.ext (D.distinct (D.tick.injective.iterate _ e)) (Fin.ext a)
  · exact (separate D missing y x _ _ g (Nat.le_of_lt_succ i.isLt) e.symm).elim

def HasClock := ∃ clock : A' → ℕ, ∀ x i, i ≤ H → clock (D.tick^[i] (D.seed x)) = i

omit [Fintype A] in
theorem finish_clock (missing : z ∉ Set.range b) : HasClock D := by
  let _ : Nonempty A := ⟨z⟩
  refine ⟨fun s => (Function.invFun (stateAt D) s).2.val,fun x i hi => ?_⟩
  let p : A × Fin (H+1) := (x,⟨i,Nat.lt_succ_of_le hi⟩)
  exact congrArg (fun u : A × Fin (H+1) => u.2.val)
    (Function.leftInverse_invFun (joint_memory D missing) p)

variable [Fintype A']

theorem lengths (optimal : Fintype.card A' = minimum (row b z H) (H+1)) (x : A) :
    wait D x + 1 = price b z H (links D x) := by
  obtain ⟨score,_,same⟩ := tight D optimal
  rw [same]
  refine le_antisymm ?_ (incoming b z H _ _)
  by_contra! lt
  have bad : (∑ a, price b z H (links D a)) < bill (row b z H) (H+1) (links D) :=
    sum_lt_sum (fun y _ => incoming b z H y (links D y)) ⟨x,mem_univ _,lt⟩
  rw [Equiv.sum_comp,← sum_price,score] at bad
  exact (lt_irrefl _ bad)

theorem shortcut (optimal : Fintype.card A' = minimum (row b z H) (H+1))
    (hit : z ∈ Set.range b) : ∃ x, D.tick (D.seed x) = D.seed z := by
  obtain ⟨x,hx⟩ := (links D).surjective z
  have d := lengths D optimal x
  rw [hx,price,ite_eq_left hit,ite_eq_left rfl] at d
  have e := arrive D x
  change successor D x = z at hx
  rw [d,hx,Function.iterate_one] at e
  exact ⟨x,e⟩

theorem clock_iff (pos : 0 < H) (optimal : Fintype.card A' = minimum (row b z H) (H+1)) :
    HasClock D ↔ z ∉ Set.range b := by
  refine ⟨?_,finish_clock D⟩
  rintro ⟨clock,hc⟩ hit
  obtain ⟨x,e⟩ := shortcut D optimal hit
  have a := hc x 1 pos
  have c := hc z 0 (Nat.zero_le _)
  rw [Function.iterate_one,e] at a
  rw [Function.iterate_zero_apply] at c
  omega

-- When a common age decoder is required, no preparation can recur
-- before the extra reading. Count the necessary states again.
variable (b H)
def hold (y : A) := H + (if y ∉ Set.range b then 1 else 0)

theorem held_size :
    ∑ y, (hold b H y + 1) =
      Fintype.card A * (H+1) + Fintype.card (GoalHold.Missing b) := by
  have e (y : A) : hold b H y + 1 = H+1 + (if y ∉ Set.range b then 1 else 0) := by
    unfold hold; omega
  simp_rw [e]
  simp [sum_add_distrib,GoalHold.Missing,Fintype.card_subtype]

variable {b H}
theorem clock_lower (clock : HasClock D) :
    Fintype.card A * (H+1) + Fintype.card (GoalHold.Missing b) ≤ Fintype.card A' := by
  obtain ⟨c,hc⟩ := clock
  have bound (x : A) : hold b H (links D x) ≤ wait D x := by
    have le : H ≤ wait D x := by
      by_contra! lt
      have a := hc x (wait D x+1) lt
      rw [arrive] at a
      have zero := hc (successor D x) 0 (Nat.zero_le _)
      rw [Function.iterate_zero_apply] at zero
      omega
    unfold hold
    split
    · rename_i miss
      by_contra! small
      have hit := overlap D x
      rw [show wait D x = H by omega] at hit
      exact miss ⟨x,(full b z H x _).mp hit⟩
    · simpa using le
  rw [← held_size,← Equiv.sum_comp (links D) (fun y => hold b H y + 1)]
  apply le_trans _ (Fintype.card_le_of_injective _ (disjoint D))
  rw [size]
  exact sum_le_sum fun x _ => Nat.add_le_add_right (bound x) 1

variable (b z H)
theorem clock_attained :
    ∃ (Q : Type) (_ : Fintype Q) (R : Run (row b z H) (H+1) Q),
      HasClock R ∧ Fintype.card Q =
        Fintype.card A * (H+1) + Fintype.card (GoalHold.Missing b) := by
  obtain ⟨g,hg⟩ := GoalHold.routing b
  let r := fun x => hold b H (g x)
  have fits (x : A) : Fits (row b z H) (H+1) x (g x) (r x) := by
    unfold r hold
    split
    · intro _ le; omega
    · rename_i hit
      exact (full b z H x (g x)).mpr (hg x (by simpa using hit))
  refine ⟨EventPhase.State r,inferInstance,schedule _ _ g r fits,?_,?_⟩
  · refine ⟨fun s => s.val.2,fun x i hi => ?_⟩
    change ((EventPhase.motion g r)^[i] (EventPhase.start r x)).val.2 = i
    rw [within g r x i (by unfold r hold; omega)]
  · rw [size,← held_size,← Equiv.sum_comp g (fun y => hold b H y + 1)]

end
end DeepThought.ResetTable
