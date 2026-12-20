import Mathlib
noncomputable section
namespace DeepThought.LineBases
abbrev F := ZMod 11
abbrev Point := F × F

def H (i j : F) : ℤ :=
  if (j-i).val ∈ ([1,3,4,5,9] : List ℕ) then 1 else -1

set_option maxHeartbeats 3000000 in
theorem table : (∀ i : F, ∑ j, H i j = -1) ∧
    (∀ i k : F, (∑ j, H i j * H k j) = if i = k then 11 else -1) := by
  decide +kernel

def c := (Real.sqrt 12-1)/11
def U (i j : F) : ℝ := (H i j - c) / Real.sqrt 12

theorem orth (i k : F) :
    (∑ j, U i j * U k j) = if i = k then 1 else 0 := by
  have a (r : F) : (∑ j, (H r j : ℝ)) = -1 := by exact_mod_cast table.1 r
  have b : (∑ j, (H i j : ℝ) * H k j) = if i = k then 11 else -1 := by
    split <;> rename_i h <;> exact_mod_cast (by simpa [h] using table.2 i k :
      (∑ j, H i j * H k j) = _)
  have eq : 11*c^2 + 2*c = 1 := by
    unfold c
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 12 by norm_num)]
  have m (j : F) : U i j * U k j =
      ((H i j : ℝ) * H k j - c*H i j - c*H k j + c^2)/12 := by
    unfold U
    rw [div_mul_div_comm,Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 12)]
    ring
  simp only [m,← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,a,b,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,F,ZMod.card]
  split <;> linarith

theorem entry (i j : F) : |U i j| ≤ 2/5 := by
  have e := Real.sq_sqrt (show (0:ℝ) ≤ 12 by norm_num)
  have p : (0:ℝ) < Real.sqrt 12 := by positivity
  have big : (3:ℝ) ≤ Real.sqrt 12 := by nlinarith
  unfold U c H
  rw [abs_le,le_div_iff₀ p,div_le_iff₀ p]
  split <;> push_cast <;> constructor <;> linarith

def basis (s : F) (i p : Point) : ℝ :=
  if p.2 = s*p.1+i.1 then U i.2 p.1 else 0

theorem rows (s : F) (i j : Point) :
    (∑ p, basis s i p * basis s j p) = if i = j then 1 else 0 := by
  rw [Fintype.sum_prod_type]
  simp only [basis,ite_mul,zero_mul,Finset.sum_ite_eq']
  by_cases e : i.1 = j.1
  · simp [e,orth,Prod.ext_iff]
  · simp [e,Prod.ext_iff]

theorem reverseGram {I : Type} [Fintype I] [DecidableEq I] (M : Matrix I I ℝ)
    (h : M * M.transpose = 1) : M.transpose * M = 1 := mul_eq_one_comm.mp h

theorem cols (s : F) (i j : Point) :
    (∑ p, basis s p i * basis s p j) = if i = j then 1 else 0 := by
  let M : Matrix Point Point ℝ := Matrix.of (basis s)
  have r : M * M.transpose = 1 := by
    ext a b
    simpa [Matrix.mul_apply,Matrix.one_apply,M] using rows s a b
  have a := congrArg (fun N : Matrix Point Point ℝ => N i j) (reverseGram M r)
  simpa [Matrix.mul_apply,Matrix.one_apply,M] using a

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

theorem cross (s t : F) (ne : s ≠ t) (i j : Point) :
    |∑ p, basis s i p * basis t j p| ≤ 4/25 := by
  let x := (j.1-i.1)/(s-t)
  rw [Fintype.sum_prod_type]
  simp only [basis,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true,mul_ite,mul_zero]
  rw [Finset.sum_eq_single x]
  · split
    · rw [abs_mul]
      exact (mul_le_mul (entry i.2 x) (entry j.2 x) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2/5)).trans (by norm_num)
    · norm_num
  · intro y _ h
    have a : s*y+i.1 ≠ t*y+j.1 := by
      intro z
      apply h
      unfold x
      apply (eq_div_iff (sub_ne_zero.mpr ne)).mpr
      linear_combination z
    simp [Ne.symm a]
  · simp

end DeepThought.LineBases
