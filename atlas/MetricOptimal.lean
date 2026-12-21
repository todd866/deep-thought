import Mathlib
namespace DeepThought.MetricOptimal
open Finset
abbrev Idx := Fin 6
abbrev Answer := Idx → Bool
def bit (x : Bool) : ℤ := if x then 1 else 0
def cut (y : Answer) (j i : Idx) : ℤ := (1 - bit (y j)) * bit (y i)

theorem binary (a b : Bool) :
    bit a - bit b ≤ (1 - bit b) * bit a := by
  cases a <;> cases b <;> decide

theorem maxCut (y : Answer) : (∑ j, ∑ i, cut y j i) ≤ 9 := by
  let k := ∑ i, bit (y i)
  have e : (∑ j, ∑ i, cut y j i) = (6-k)*k := by
    simp only [cut,← Finset.mul_sum,← Finset.sum_mul,Finset.sum_sub_distrib]
    simp [k]
  rw [e]
  nlinarith [sq_nonneg (k-3)]

/-- A paired transfer from a return to a different participant.
The same history before the final event gives the same memory on both sides. -/
def gain {M : Type} (y : M → Answer) (m : Idx → Idx → Idx → M) : ℤ :=
  ∑ j, ∑ i, ∑ k, if i ≠ j ∧ k ≠ i ∧ k ≠ j then
    bit (y (m j i k) i) - bit (y (m j i k) j) else 0

theorem cap (j i : Idx) (y : Answer) : 0 ≤ cut y j i := by
  unfold cut
  cases y j <;> cases y i <;> decide

theorem charge (j i : Idx) (y : Answer) :
    (∑ k : Idx, if i ≠ j ∧ k ≠ i ∧ k ≠ j then cut y j i else 0) = 4 * cut y j i := by
  by_cases e : i = j
  · subst i
    simp only [ne_eq,not_true_eq_false,false_and,ite_false,Finset.sum_const_zero]
    unfold cut
    cases y j <;> decide
  · have a : (univ.filter (fun k : Idx => i ≠ j ∧ k ≠ i ∧ k ≠ j)) =
        (univ.erase i).erase j := by ext k; simp [e,and_comm]
    rw [← Finset.sum_filter,a,Finset.sum_const]
    have c : ((univ.erase i).erase j).card = 4 := by
      rw [Finset.card_erase_of_mem (by simp [Ne.symm e]),Finset.card_erase_of_mem (mem_univ i)]
      decide
    rw [c]; simp

theorem memoryBound {M : Type} [Fintype M] (y : M → Answer) (m : Idx → Idx → Idx → M) :
    gain y m ≤ 36 * (Fintype.card M : ℤ) := by
  unfold gain
  calc
    _ ≤ ∑ j, ∑ i, ∑ k : Idx, ∑ a : M,
        if i ≠ j ∧ k ≠ i ∧ k ≠ j then cut (y a) j i else 0 := by
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro k _
      split
      next h =>
        exact (binary _ _).trans (Finset.single_le_sum (f := fun a => cut (y a) j i)
          (fun a _ => cap j i (y a)) (mem_univ (m j i k)))
      next => simp
    _ = ∑ a : M, 4 * ∑ j, ∑ i, cut (y a) j i := by
      simp_rw [Finset.mul_sum,← charge]
      conv_lhs =>
        arg 2; ext j; arg 2; ext i; rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext j; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    _ ≤ ∑ _a : M, (36:ℤ) := by
      apply Finset.sum_le_sum
      intro a _
      linarith [maxCut (y a)]
    _ = _ := by simp [mul_comm]

def splitAnswer (a : Bool) (i : Idx) : Bool := decide (i.val < 3) != a

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem attainBit :
    gain splitAnswer (fun j _ _ => decide (j.val < 3)) = 72 := by decide +kernel

theorem fullBound {M : Type} (y : M → Answer) (m : Idx → Idx → Idx → M) :
    gain y m ≤ 120 := by
  let ref : Idx → Answer := fun j i => decide (i ≠ j)
  have r : gain ref (fun j _ _ => j) = 120 := by decide +kernel
  rw [← r]
  unfold gain
  apply Finset.sum_le_sum
  intro j _
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro k _
  split
  next h =>
    simp only [ref,decide_eq_true h.1,ne_eq,not_true_eq_false,decide_false]
    cases y (m j i k) i <;> cases y (m j i k) j <;> decide
  next => exact le_rfl

/-- No loss requires opposite answers on every positive/negative pair. -/
def perfect {M : Type} (y : M → Answer) (save : Idx → Idx → M) :=
  ∀ j k, j ≠ k → y (save j k) j = false ∧
    ∀ i, i ≠ j → i ≠ k → y (save j k) i = true

def other (j : Idx) : Idx := ⟨(j.val+1)%6,by omega⟩

theorem minimum {M : Type} [Fintype M] (y : M → Answer) (save : Idx → Idx → M)
    (p : perfect y save) : 6 ≤ Fintype.card M := by
  have diff : ∀ a : Idx, a ≠ other a := by decide +kernel
  have inj : Function.Injective (fun j => save j (other j)) := by
    intro j l eq
    change save j (other j) = save l (other l) at eq
    by_contra ne
    obtain ⟨a,b⟩ := p j (other j) (diff j)
    obtain ⟨c,d⟩ := p l (other l) (diff l)
    rw [eq] at a b
    have u : l = other j := by
      by_contra e
      exact Bool.false_ne_true (c.symm.trans (b l (Ne.symm ne) e))
    have v : j = other l := by
      by_contra e
      exact Bool.false_ne_true (a.symm.trans (d j ne e))
    have nocycle : ∀ a : Idx, a ≠ other (other a) := by decide +kernel
    rw [u] at v
    exact nocycle j v
  simpa [Idx] using Fintype.card_le_of_injective _ inj

theorem enough : perfect (fun j i : Idx => decide (i ≠ j)) (fun j _ => j) := by
  intro j k _
  exact ⟨by simp,fun i ne _ => by simp [ne]⟩

end DeepThought.MetricOptimal
