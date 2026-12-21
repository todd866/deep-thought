import Mathlib
namespace DeepThought.SelectorHistory
open Finset
variable {t : ℕ} {X : Type} [Fintype X]
abbrev Track (t : ℕ) := Fin t → Bool
/-- An active gate forces agreement. An idle gate leaves a fair bit. -/
def weight (s y : Bool) : ℤ := if s then (if y then 2 else 0) else 1
def probe (r y : Bool) : ℤ := if r then (if y then 1 else -1) else (if y then 0 else 2)
def visible (f : X → Track t) (y : Track t) : ℤ :=
  ∑ x, ∏ i, weight (f x i) (y i)
def count (f : X → Track t) (r : Track t) : ℤ := ∑ x, if f x = r then 1 else 0
def readout (v : Track t → ℤ) (r : Track t) : ℤ :=
  ∑ y, v y * ∏ i, probe (r i) (y i)

theorem one (s r : Bool) :
    ∑ y, weight s y * probe r y = if s = r then 2 else 0 := by
  cases s <;> cases r <;> norm_num [Fintype.sum_bool,weight,probe]

theorem isolate (s r : Track t) :
    ∑ y : Track t, ∏ i, weight (s i) (y i) * probe (r i) (y i) =
      if s = r then (2:ℤ)^t else 0 := by
  rw [← Fintype.prod_sum (fun i y => weight (s i) y * probe (r i) y)]
  simp_rw [one]
  by_cases e : s = r
  · simp [e]
  rw [ite_eq_right e]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp e
  exact prod_eq_zero (mem_univ i) (by simp [hi])

theorem recover (f : X → Track t) (r : Track t) :
    readout (visible f) r = count f r * 2^t := by
  unfold readout visible count
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp_rw [← prod_mul_distrib]
  rw [isolate]
  split <;> simp

theorem identifiable {Z : Type} [Fintype Z] (f : X → Track t) (g : Z → Track t)
    (same : ∀ y, visible f y * (Fintype.card Z : ℤ) = visible g y * (Fintype.card X : ℤ))
    (r : Track t) :
    count f r * (Fintype.card Z : ℤ) = count g r * (Fintype.card X : ℤ) := by
  have e : readout (visible f) r * (Fintype.card Z : ℤ) =
      readout (visible g) r * (Fintype.card X : ℤ) := by
    unfold readout
    rw [sum_mul,sum_mul]
    apply sum_congr rfl
    intro y _
    rw [mul_right_comm,same,mul_right_comm]
  rw [recover,recover,mul_right_comm,mul_right_comm (count g r)] at e
  exact mul_right_cancel₀ (by norm_num : (2:ℤ)^t ≠ 0) e

def tape (A : Finset (Fin b)) (x : Fin t → Fin b) : Track t :=
  fun i => decide (x i ∈ A)

theorem activeCount {b : ℕ} (A : Finset (Fin b)) :
    count (tape (t := t) A) (fun _ => true) = (A.card:ℤ)^t := by
  have e (x : Fin t → Fin b) :
      (if tape A x = (fun _ => true) then (1:ℤ) else 0) =
      ∏ i, if x i ∈ A then (1:ℤ) else 0 := by
    by_cases h : ∀ i, x i ∈ A
    · simp [tape,funext_iff,h]
    push Not at h
    obtain ⟨i,hi⟩ := h
    have ne : tape A x ≠ (fun _ => true) := by
      intro a
      simpa [tape,hi] using congrFun a i
    rw [ite_eq_right ne,prod_eq_zero (mem_univ i) (by simp [hi])]
  unfold count
  simp_rw [e]
  rw [← Fintype.prod_sum (fun (_ : Fin t) (j : Fin b) => if j ∈ A then (1:ℤ) else 0)]
  simp

theorem memory {b : ℕ} (A : Finset (Fin b)) (cop : Nat.Coprime A.card b)
    (f : X → Track t)
    (same : ∀ y, visible f y * (Fintype.card (Fin t → Fin b) : ℤ) =
        visible (tape A) y * (Fintype.card X : ℤ)) :
    b^t ∣ Fintype.card X := by
  have e := identifiable f (tape A) same (fun _ => true)
  rw [activeCount,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at e
  have d : (b:ℤ)^t ∣ (A.card:ℤ)^t * Fintype.card X := by
    rw [← e,Nat.cast_pow]
    exact dvd_mul_left _ _
  have dn : b^t ∣ A.card^t * Fintype.card X := by exact_mod_cast d
  exact ((cop.pow_left t).pow_right t).symm.dvd_of_dvd_mul_left dn

open scoped Fin.CommRing
variable {b : ℕ}
def rotate (x : Fin (t+1) → Fin b) := fun i => x (finRotate (t+1) i)

theorem reversible : Function.Bijective (rotate (t := t) (b := b)) := by
  let inv := fun (x : Fin (t+1) → Fin b) i => x ((finRotate (t+1)).symm i)
  have l : Function.LeftInverse inv rotate := by intro x; funext i; simp [inv,rotate]
  have r : Function.RightInverse inv rotate := by intro x; funext i; simp [inv,rotate]
  exact ⟨l.injective,r.surjective⟩

theorem advance (x : Fin (t+1) → Fin b) (j : ℕ) (i : Fin (t+1)) :
    rotate^[j] x i = x (i+(j : Fin (t+1))) := by
  induction j generalizing i with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply',rotate,ih,finRotate_apply,Nat.cast_succ]
    congr 1
    ac_rfl

def history (F : X → X) (read : X → Bool) (x : X) : Track t :=
  fun j => read (F^[j.val] x)

theorem ring (A : Finset (Fin b)) :
    history (t := t+1) rotate (fun x => decide (x 0 ∈ A)) = tape A := by
  funext x j
  simp [history,advance,tape]

theorem returns (x : Fin (t+1) → Fin b) : rotate^[t+1] x = x := by
  funext i
  rw [advance]
  simp

theorem sharp (A : Finset (Fin b)) :
    ∃ (F : (Fin (t+1) → Fin b) → (Fin (t+1) → Fin b)) (read : (Fin (t+1) → Fin b) → Bool),
      Function.Bijective F ∧ history (t := t+1) F read = tape A ∧
      Fintype.card (Fin (t+1) → Fin b) = b^(t+1) :=
  ⟨rotate,fun x => decide (x 0 ∈ A),reversible,ring A,by simp⟩

theorem nextRound (hb : 1 < b) (A : Finset (Fin b)) (cop : Nat.Coprime A.card b)
    (size : Fintype.card X = b^t) (f : X → Track (t+1)) :
    ∃ y, visible f y * (Fintype.card (Fin (t+1) → Fin b) : ℤ) ≠
        visible (tape A) y * (Fintype.card X : ℤ) := by
  by_contra! same
  have d := memory A cop f same
  rw [size] at d
  have u : 0 < b^t := pow_pos (by omega) _
  have v := Nat.le_of_dvd u d
  rw [pow_succ] at v
  exact (lt_mul_of_one_lt_right u hb).not_ge v
end DeepThought.SelectorHistory
