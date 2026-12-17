import ObserverArchive

noncomputable section
namespace DeepThought.ObserverStopped
open Finset ObserverArchive ObserverCube

-- One selection of a witness for every finite word, at one fixed offset.
theorem library {R : Type} [Fintype R] (file : (ℝ → ℝ) → R) (delay : ℕ) :
    ∃ (r : R) (n : ℕ) (pick : (k : ℕ) → (Fin k → Bool) → Stream),
      delay ≤ n ∧ ∀ k b, finiteWord (pick k b) ∧ file (signal (encode (pick k b))) = r ∧
        ∀ i : Fin k, pick k b (n+i.val) = b i := by
  obtain ⟨z,_,m,h⟩ := localBlocks file
  let n := max m delay
  choose pick law using h n (le_max_left _ _)
  refine ⟨_,n,pick,le_max_right _ _,fun k b =>
    ⟨(law k b).1,(law k b).2.1,?_⟩⟩
  intro i
  have eq := (law k b).2.2.2.2 i
  rw [readBit] at eq
  exact Bool.eq_iff_iff.mpr eq

theorem room (j : ℕ) : j+1 ≤ 2^j := by
  induction j with
  | zero => norm_num
  | succ j ih => rw [pow_succ]; omega

-- Header: j ones, a zero, then random payload to length 2^j.
def weight (j : ℕ) : ℝ := (1/2:ℝ)^(j+1)

theorem mass : HasSum weight 1 := by
  have h : HasSum (fun j : ℕ => (1/2:ℝ)^j) 2 := by
    convert hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) using 1
    norm_num
  unfold weight
  simpa [pow_succ] using h.mul_right (1/2:ℝ)

-- Collapse all j ≥ r into one tail when k ≤ 2^r.
def info (k r : ℕ) : ℝ :=
  (∑ j ∈ range r, weight j * (min k (2^j) : ℕ)) + k * (1/2:ℝ)^r

theorem extend (k r : ℕ) (h : k ≤ 2^r) : info k (r+1) = info k r := by
  unfold info
  rw [sum_range_succ, min_eq_left h, weight, pow_succ]
  ring

theorem segment (k r : ℕ) (h : ∀ j < r, 2^j ≤ k) :
    info k r = (r:ℝ)/2 + k*(1/2:ℝ)^r := by
  have one : ∀ j ∈ range r, weight j * (min k (2^j) : ℕ) = (1/2:ℝ) := by
    intro j hj
    rw [min_eq_right (h j (mem_range.mp hj)), weight, pow_succ]
    push_cast
    rw [mul_right_comm, ← mul_pow]
    norm_num
  unfold info
  rw [sum_congr rfl one, sum_const, card_range, nsmul_eq_mul]
  ring

theorem powers (r : ℕ) : info (2^r) r = (r:ℝ)/2+1 := by
  rw [segment _ _ (fun _ h => Nat.pow_le_pow_right (by decide) h.le)]
  push_cast
  rw [← mul_pow]
  norm_num

end DeepThought.ObserverStopped
