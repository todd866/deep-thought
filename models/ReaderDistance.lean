import ReaderTree
import Mathlib.InformationTheory.Hamming

/-! Disjoint error balls characterise recovery of a fixed transcript.
A site with four possible preparations needs at least 3e+2 individual
measurements when e reported bits may be false. -/
namespace DeepThought.ReaderDistance
open ReaderTree Function Finset
variable {X I : Type*} [Fintype I] {n e : ℕ}

def Safe (code : X → I → Bool) (e : ℕ) :=
  ∀ x y z, hammingDist (code x) z ≤ e → hammingDist (code y) z ≤ e → x = y

theorem overlap (x y : I → Bool) (h : hammingDist x y ≤ 2*e) :
    ∃ z, hammingDist x z ≤ e ∧ hammingDist y z ≤ e := by
  classical
  let D := univ.filter (fun i => x i ≠ y i)
  have bound : D.card ≤ 2*e := h
  obtain ⟨S,sub,len⟩ := exists_subset_card_eq (min_le_right e D.card)
  let z := fun i => if i ∈ S then y i else x i
  refine ⟨z,?_,?_⟩
  · have H : univ.filter (fun i => x i ≠ z i) ⊆ S := by
      intro i hi
      by_contra no
      simp [z,no] at hi
    exact (card_le_card H).trans (by omega)
  · have H : univ.filter (fun i => y i ≠ z i) ⊆ D \ S := by
      intro i hi
      by_cases yes : i ∈ S
      · simp [z,yes] at hi
      · exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ i,
          fun eq => (mem_filter.mp hi).2 (by simp [z,yes,eq])⟩,yes⟩
    exact (card_le_card H).trans (by rw [card_sdiff_of_subset sub]; omega)

theorem criterion (code : X → I → Bool) :
    Safe code e ↔ ∀ x y, x ≠ y → 2*e+1 ≤ hammingDist (code x) (code y) := by
  constructor
  · intro safe x y ne
    by_contra! h
    obtain ⟨z,a,b⟩ := overlap (code x) (code y) (by omega : hammingDist (code x) (code y) ≤ 2*e)
    exact ne (safe x y z a b)
  · intro dist x y z a b
    by_contra ne
    have h := dist x y ne
    have tri := hammingDist_triangle_right (code x) (code y) z
    omega

theorem total (x y : I → Bool) :
    hammingDist x y = ∑ k, miss (x k) (y k) := by
  have point (k : I) : miss (x k) (y k) = if x k ≠ y k then 1 else 0 := by
    by_cases h : x k = y k <;> simp [h,miss]
  simp_rw [point]
  rw [sum_boole]
  rfl

def record (q : I → Query n) (x : Config n) (k : I) := ask (q k) x

def visits (q : I → Query n) (i : Fin n) : ℕ := ∑ k, if i = (q k).site then 1 else 0

theorem spent (q : I → Query n) (x : Config n) (i : Fin n) :
    ∑ a, hammingDist (record q x) (record q (update x i a)) = 2 * visits q i := by
  simp_rw [total,record]
  rw [sum_comm]
  unfold visits
  rw [mul_sum]
  apply sum_congr rfl
  intro k _
  rw [local_sum]
  split <;> decide

theorem each (q : I → Query n) (ok : Safe (record q) e) (i : Fin n) :
    3*e+2 ≤ visits q i := by
  let x : Config n := fun _ => (false,false)
  have bound : (∑ _a : Letter, (2*e+1)) ≤
      ∑ a, (hammingDist (record q x) (record q (update x i a)) +
        if a = x i then 2*e+1 else 0) := by
    apply sum_le_sum
    intro a _
    by_cases h : a = x i
    · rw [ite_eq_left h]; omega
    · rw [ite_eq_right h,add_zero]
      apply (criterion _).mp ok
      intro eq
      exact h (by simpa using congrFun eq.symm i)
  rw [sum_const,card_univ,smul_eq_mul,show Fintype.card Letter = 4 by decide,
    sum_add_distrib,spent,sum_ite_eq',ite_eq_left (mem_univ _)] at bound
  omega

theorem lower (q : I → Query n) (ok : Safe (record q) e) :
    n*(3*e+2) ≤ Fintype.card I := by
  have h := sum_le_sum (s := univ) (fun i _ => each q ok i)
  unfold visits at h
  rw [sum_comm] at h
  simpa using h

end DeepThought.ReaderDistance
