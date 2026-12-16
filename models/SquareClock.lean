import SquareLocal
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Perm.Basic

/-! A reversible source of common cards. Each line reveals its card. -/
namespace DeepThought.SquareClock
open SquareLocal Function
abbrev Card := Fin 4
abbrev Word (k : ℕ) := Fin k → Card
variable {k : ℕ}

def mask (a : Card) (i j : Index) : Bit :=
  let x : Bit := ↑(a.val / 2)
  let y : Bit := ↑(a.val % 2)
  if i+j = 0 then x else if i+j = 1 then y else x+y

def row (i : Index) (a : Card) (j : Index) := optimum.alice i j + mask a i j
def col (j : Index) (a : Card) (i : Index) := optimum.bob j i + mask a i j

theorem legal : ∀ (i : Index) (a : Card),
    (∑ j, row i a j) = 0 ∧ (∑ j, col i a j) = 1 := by decide

theorem recover : ∀ (i : Index) (a b : Card),
    ((∀ j, row i a j = row i b j) → a = b) ∧
    ((∀ j, col i a j = col i b j) → a = b) := by decide

theorem mismatch : ∀ (i j : Index) (a : Card),
    row i a j ≠ col j a i ↔ i = 0 ∧ j = 2 := by decide

/-- The support for each common state is a rectangle by private independence. -/
theorem states {S : Type*} [Fintype S] (A B : S → Word k → Prop)
    (full : ∀ w, ∃ s, A s w ∧ B s w)
    (agree : ∀ s u v, A s u → B s v → u = v) :
    4^k ≤ Fintype.card S := by
  choose f hf using full
  have inj : Injective f := by
    intro u v e
    apply agree (f u) u v (hf u).1
    rw [e]
    exact (hf v).2
  simpa only [Word,Card,Fintype.card_fun,Fintype.card_fin] using
    Fintype.card_le_of_injective f inj

def tail (w : Word (k+1)) : Word k := fun i => w i.succ

def step (f : Word k → Equiv.Perm Card) (w : Word (k+1)) : Word (k+1) :=
  Fin.lastCases (f (tail w) (w 0)) (tail w)

theorem shift (f : Word k → Equiv.Perm Card) (w : Word (k+1)) (i : Fin k) :
    step f w i.castSucc = w i.succ := by simp [step,tail]

theorem end_card (f : Word k → Equiv.Perm Card) (w : Word (k+1)) :
    step f w (Fin.last k) = f (tail w) (w 0) := by simp [step]

theorem reversible (f : Word k → Equiv.Perm Card) : Bijective (step f) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,rfl⟩
  intro u v h
  have e : tail u = tail v := by
    funext i
    simpa only [shift,tail] using congrFun h i.castSucc
  have a := congrFun h (Fin.last k)
  rw [end_card,end_card,e] at a
  funext i
  cases i using Fin.cases with
  | zero => exact (f (tail v)).injective a
  | succ j => exact congrFun e j

theorem window (f : Word k → Equiv.Perm Card) (w : Word (k+1)) (i : Fin (k+1)) :
    (step f)^[i.val] w 0 = w i := by
  suffices aux : ∀ (n : ℕ) (j : Fin (k+1)) (h : j.val+n < k+1),
      (step f)^[n] w j = w ⟨j.val+n,h⟩ by
    simpa using aux i.val 0 (by simpa using i.isLt)
  intro n
  induction n with
  | zero => intro j h; rfl
  | succ n ih =>
    intro j h
    let m : Fin k := ⟨j.val,by omega⟩
    have eq : j = m.castSucc := Fin.ext rfl
    rw [iterate_succ_apply']
    have a := shift f ((step f)^[n] w) m
    rw [← eq] at a
    rw [a,ih m.succ (by simp [m]; omega)]
    congr 1
    apply Fin.ext
    simp [m]
    omega

theorem next_card (f : Word k → Equiv.Perm Card) (w : Word (k+1)) :
    (step f)^[k+1] w 0 = f (tail w) (w 0) := by
  rw [iterate_succ_apply]
  exact (window f (step f w) (Fin.last k)).trans (end_card f w)

end DeepThought.SquareClock
