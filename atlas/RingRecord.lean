import Mathlib

namespace DeepThought.RingRecord
open Finset
noncomputable section
variable {n : ℕ}
abbrev Word (n : ℕ) := Fin n → Bool

def node (w : Word n) : Word (n+1) := Fin.cons false w
def next (i : Fin (n+1)) : Fin (n+1) := Fin.lastCases 0 Fin.succ i
def edge (w : Word n) (i : Fin (n+1)) := xor (node w i) (node w (next i))
def sign (b : Bool) : ℝ := if b then -1 else 1
def read (w : Word n) (i : Fin (n+1)) := sign (edge w i)

theorem product (w : Word n) (i : Fin (n+1)) :
    read w i = sign (node w i) * sign (node w (next i)) := by
  unfold read edge
  cases node w i <;> cases node w (next i) <;> norm_num [sign]

theorem square (b : Bool) : sign b * sign b = 1 := by cases b <;> norm_num [sign]

theorem energy (w : Word n) : (∑ i, read w i ^ 2) = (n:ℝ)+1 := by
  simp [read, pow_two, square]

theorem closed (w : Word n) : ∏ i, read w i = 1 := by
  have perm : (∏ i, sign (node w (next i))) = ∏ i, sign (node w i) := by
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_succ (fun i => sign (node w i))]
    simp [next,mul_comm]
  simp_rw [product]
  rw [Finset.prod_mul_distrib, perm, ← Finset.prod_mul_distrib]
  simp [square]

theorem unique : Function.Injective (edge (n := n)) := by
  intro w z e
  have same (i : Fin (n+1)) : node w i = node z i := by
    induction i using Fin.induction with
    | zero => simp [node]
    | succ i ih =>
      have t := congrFun e i.castSucc
      simp only [edge,next,Fin.lastCases_castSucc,ih] at t
      cases h : node z i.castSucc <;> simp [h] at t <;> exact t
  funext i
  simpa [node] using same i.succ

theorem missing (w : Word n) (p : Fin (n+1)) :
    read w p = ∏ i ∈ univ.erase p, read w i := by
  have h := mul_prod_erase univ (read w) (mem_univ p)
  rw [closed] at h
  calc
    read w p = read w p * (read w p * ∏ i ∈ univ.erase p, read w i) := by rw [h,mul_one]
    _ = _ := by rw [← mul_assoc]; simp [read,square]

theorem erase (w z : Word n) (p : Fin (n+1)) (h : ∀ i, i ≠ p → edge w i = edge z i) :
    w = z := by
  apply unique
  funext i
  by_cases e : i = p
  · subst i
    have eq : read w p = read z p := by
      rw [missing w p,missing z p]
      apply prod_congr rfl
      intro j hj
      rw [read,read,h j (mem_erase.mp hj).1]
    unfold read at eq
    cases a : edge w p <;> cases b : edge z p <;> first | rfl | norm_num [a,b,sign] at eq
  exact h i e

def dropOne (p : Fin (n+1)) (w : Word n) : Word n := fun i => edge w (p.succAbove i)

theorem complete (p : Fin (n+1)) : Function.Bijective (dropOne p) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,rfl⟩
  intro w z e
  apply erase w z p
  intro i ne
  obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq ne
  exact congrFun e j

theorem twoLost (p q : Fin (n+1)) (ne : p ≠ q) (w : Word n) :
    ∃ z, z ≠ w ∧ ∀ i, edge z i ≠ edge w i ↔ i = p ∨ i = q := by
  let t := fun i => if i = q then !(edge w i) else edge w i
  obtain ⟨z,hz⟩ := (complete p).2 (fun j => t (p.succAbove j))
  have h (i : Fin (n+1)) (e : i ≠ p) : edge z i = t i := by
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq e
    exact congrFun hz j
  have a : edge z q ≠ edge w q := by rw [h q ne.symm]; simp [t]
  have b : z ≠ w := fun e => a (by rw [e])
  have c : edge z p ≠ edge w p := by
    intro hp
    apply b
    apply erase z w q
    intro i hi
    by_cases e : i = p
    · exact e.symm ▸ hp
    rw [h i e]
    simp [t,hi]
  refine ⟨z,b,fun i => ?_⟩
  by_cases u : i = p
  · subst i; simp [c]
  by_cases v : i = q
  · subst i; simp [a]
  rw [h i u]
  simp [t,u,v]

def gap (w z : Word n) (i : Fin (n+1)) := (read w i - read z i)^2 / 4

theorem gapValue (w z : Word n) (i : Fin (n+1)) :
    gap w z i = if edge w i ≠ edge z i then 1 else 0 := by
  unfold gap read
  cases edge w i <;> cases edge z i <;> norm_num [sign]

theorem separation (w z : Word n) (ne : w ≠ z) :
    2 ≤ ∑ i, gap w z i := by
  obtain ⟨p,hp⟩ := Function.ne_iff.mp (show edge w ≠ edge z from fun h => ne (unique h))
  obtain ⟨q,hq,h⟩ : ∃ q, q ≠ p ∧ edge w q ≠ edge z q := by
    by_contra! e
    exact ne (erase w z p e)
  have b := Finset.sum_le_sum_of_subset_of_nonneg (s := {q,p}) (t := univ)
    (f := gap w z) (subset_univ _) (fun i _ _ => by unfold gap; positivity)
  norm_num [hq,gapValue,hp,h] at b
  simpa [gapValue] using b

theorem attained (p q : Fin (n+1)) (ne : p ≠ q) (w : Word n) :
    ∃ z, z ≠ w ∧ ∑ i, gap z w i = 2 := by
  obtain ⟨z,b,h⟩ := twoLost p q ne w
  refine ⟨z,b,?_⟩
  have e (i : Fin (n+1)) : gap z w i =
      (if i = p then (1:ℝ) else 0) + (if i = q then 1 else 0) := by
    simp only [gapValue,h]
    by_cases g : i = p
    · subst i; simp [ne]
    simp [g]
  simp_rw [e]
  rw [sum_add_distrib]
  norm_num

theorem minimal {m : ℕ} (f : Word n → Word (m+1)) (p : Fin (m+1))
    (recovers : ∀ w z, (∀ i, i ≠ p → f w i = f z i) → w = z) :
    n+1 ≤ m+1 := by
  have h : Function.Injective (fun w j => f w (p.succAbove j)) := by
    intro w z e
    apply recovers
    intro i ne
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq ne
    exact congrFun e j
  have b := Fintype.card_le_of_injective _ h
  simp [Word] at b
  exact Nat.succ_le_succ ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp b)

theorem exactlyTwo (p q : Fin (n+1)) (ne : p ≠ q) (w : Word n) :
    ∃ z, z ≠ w ∧ ∀ v, (∀ i, i ≠ p → i ≠ q → edge v i = edge w i) ↔ v = w ∨ v = z := by
  obtain ⟨z,b,h⟩ := twoLost p q ne w
  have same (i : Fin (n+1)) (a : i ≠ p) (c : i ≠ q) : edge z i = edge w i := by
    by_contra f
    exact (h i |>.mp f).elim a c
  refine ⟨z,b,fun v => ⟨?_,?_⟩⟩
  · intro agree
    by_cases e : edge v q = edge w q
    · left
      apply erase v w p
      intro i hi
      by_cases g : i = q
      · exact g.symm ▸ e
      exact agree i hi g
    right
    apply erase v z p
    intro i hi
    by_cases g : i = q
    · subst i
      have a := (h q).mpr (Or.inr rfl)
      cases c : edge v q <;> cases d : edge z q <;> cases f : edge w q <;> simp_all
    exact (agree i hi g).trans (same i hi g).symm
  · rintro (rfl|rfl)
    · exact fun _ _ _ => rfl
    · exact same

def level (w : Word n) : Fin (n+1) → ℝ := Fin.cons 1 (fun j => sign (w j))

/-- Each output uses at most two input signs, with a fixed positive anchor. -/
theorem localProduct (w : Word n) (i : Fin (n+1)) :
    read w i = (level w i) *
      (level w (next i)) := by
  have e (j : Fin (n+1)) : sign (node w j) = level w j := by
    cases j using Fin.cases <;> simp [node,sign,level]
  rw [product,e,e]

end
end DeepThought.RingRecord
