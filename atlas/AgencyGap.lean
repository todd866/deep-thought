import Mathlib
import BlindRigidity
namespace DeepThought.AgencyGap
open DeepThought.BlindRigidity
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
abbrev Cube (V : Type) := V → Bool
abbrev Table (V : Type) := Cube V → ℝ

omit [Fintype V] in
private theorem twice (x : Cube V) (i : V) : toggle (toggle x i) i = x := by
  funext j
  by_cases h : j = i <;> simp [toggle,h]

omit [Fintype V] in
private theorem commute (x : Cube V) (i j : V) :
    toggle (toggle x i) j = toggle (toggle x j) i := by
  by_cases h : i = j
  · subst j; rfl
  funext k
  by_cases a : k = i <;> by_cases b : k = j <;> simp_all [toggle,Ne.symm h]

private theorem reindex (f : Table V) (i : V) : ∑ x, f (toggle x i) = ∑ x, f x := by
  let e : Equiv.Perm (Cube V) := ⟨fun x => toggle x i, fun x => toggle x i,
    fun x => twice x i, fun x => twice x i⟩
  exact Equiv.sum_comp e f

def avg (f : Table V) (i : V) : Table V := fun x => (f x + f (toggle x i))/2
def defect (f : Table V) (i : V) := (∑ x, |f x - f (toggle x i)|)/2

private theorem contract (f : Table V) (i j : V) : defect (avg f i) j ≤ defect f j := by
  let g := fun x => |f x - f (toggle x j)|
  have a : ∑ x, |avg f i x - avg f i (toggle x j)| ≤ ∑ x, (g x + g (toggle x i))/2 := by
    apply Finset.sum_le_sum
    intro x _
    unfold avg g
    rw [commute x j i]
    have e := abs_add_le (f x - f (toggle x j)) (f (toggle x i) - f (toggle (toggle x i) j))
    rw [show (f x + f (toggle x i))/2 - (f (toggle x j) + f (toggle (toggle x i) j))/2 =
      ((f x - f (toggle x j)) + (f (toggle x i) - f (toggle (toggle x i) j)))/2 by ring,
      abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact div_le_div_of_nonneg_right e (by norm_num)
  rw [← Finset.sum_div,Finset.sum_add_distrib,reindex g i] at a
  unfold defect
  unfold g at a
  linarith

private theorem symmetrise (s : Finset V) (f : Table V)
    (fixed : ∀ i ∉ s, ∀ x, f (toggle x i) = f x) :
    ∑ x, |f x| ≤ |∑ x, f x| + ∑ i ∈ s, defect f i := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    have c : f = fun _ => f (fun _ => false) := funext (connected f (fun x i => fixed i (by simp) x))
    conv_lhs => rw [c]
    conv_rhs => rw [c]
    simp [abs_mul]
  | @insert i s hi ih =>
    have keep : ∀ j ∉ s, ∀ x, avg f i (toggle x j) = avg f i x := by
      intro j hj x
      by_cases h : j = i
      · subst j; simp [avg,twice,add_comm]
      have b := fixed j (by simp [h,hj])
      unfold avg
      rw [commute x j i,b,b]
    have z := ih (avg f i) keep
    have mass : ∑ x, avg f i x = ∑ x, f x := by
      unfold avg
      rw [← Finset.sum_div,Finset.sum_add_distrib,reindex f i]
      ring
    rw [mass] at z
    have a : ∑ x, |f x| ≤ ∑ x, (|avg f i x| + |f x - f (toggle x i)|/2) := by
      apply Finset.sum_le_sum
      intro x _
      have e := abs_add_le (avg f i x) ((f x-f (toggle x i))/2)
      rw [show avg f i x + (f x-f (toggle x i))/2 = f x by unfold avg; ring,
        abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at e
      exact e
    rw [Finset.sum_add_distrib,← Finset.sum_div] at a
    have le : ∑ j ∈ s, defect (avg f i) j ≤ ∑ j ∈ s, defect f j :=
      Finset.sum_le_sum fun j _ => contract f i j
    rw [Finset.sum_insert hi]
    unfold defect at *
    linarith

def sign (x : Cube V) : ℝ := ∏ i, (if x i then (-1:ℝ) else 1)
private theorem flip (y : V → Bool) (i : V) : sign (toggle y i) = -sign y := by
    unfold sign
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ (fun j => if y j then (-1:ℝ) else 1) (Finset.mem_univ i)]
    have r : (∏ j ∈ Finset.univ.erase i, if toggle y i j then (-1:ℝ) else 1) =
        ∏ j ∈ Finset.univ.erase i, if y j then (-1:ℝ) else 1 := by
      apply Finset.prod_congr rfl
      intro j hj
      simp [toggle, (Finset.mem_erase.mp hj).1]
    rw [r]
    cases e : y i <;> simp [toggle,e]
omit [DecidableEq V] in
private theorem unit (x : Cube V) : |sign x| = 1 := by
  unfold sign
  rw [Finset.abs_prod]
  apply Finset.prod_eq_one
  intro i _
  split <;> norm_num

-- d is the signed difference between the two action-conditioned laws.
def full (d : Table V) := (∑ x, |d x|)/2
def gap (d : Table V) := |∑ x, d x * sign x|/2
-- Each deleted-coordinate pattern occurs twice in the sum over x.
def deleted (d : Table V) (i : V) := (∑ x, |d x + d (toggle x i)|)/4

theorem lower (d : Table V) : gap d ≤ full d := by
  unfold gap full
  have h := Finset.abs_sum_le_sum_abs (fun x => d x * sign x) Finset.univ
  simp only [abs_mul,unit,mul_one] at h
  exact div_le_div_of_nonneg_right h (by norm_num)

theorem upper (d : Table V) : full d ≤ gap d + ∑ i, deleted d i := by
  let f := fun x => d x * sign x
  have a := symmetrise Finset.univ f (by simp)
  have e (i : V) : defect f i = 2 * deleted d i := by
    have b (x : Cube V) : |f x - f (toggle x i)| = |d x + d (toggle x i)| := by
      unfold f
      rw [flip,mul_neg,sub_neg_eq_add,← add_mul,abs_mul,unit,mul_one]
    unfold defect deleted
    simp_rw [b]
    ring
  simp_rw [e] at a
  rw [← Finset.mul_sum] at a
  unfold f at a
  simp only [abs_mul,unit,mul_one] at a
  unfold full gap
  linarith

theorem invisible (d : Table V) (h : ∀ i, deleted d i = 0) : full d = gap d := by
  apply le_antisymm _ (lower d)
  simpa [h] using upper d

def coefficient (d : Table V) := (∑ x, d x * sign x) / (Fintype.card (Cube V) : ℝ)
def residual (d : Table V) : Table V := fun x => d x - coefficient d * sign x

theorem stable (d : Table V) : full (residual d) ≤ ∑ i, deleted d i := by
  have sq (x : Cube V) : sign x * sign x = 1 := by
    rw [← sq,← sq_abs,unit,one_pow]
  have z : gap (residual d) = 0 := by
    unfold gap residual
    simp_rw [sub_mul,mul_assoc (coefficient d),sq,mul_one]
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    have pos : (Fintype.card (Cube V) : ℝ) ≠ 0 := by positivity
    unfold coefficient
    rw [mul_div_cancel₀ _ pos,sub_self,abs_zero,zero_div]
  have e (i : V) : deleted (residual d) i = deleted d i := by
    unfold deleted residual
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    rw [flip]
    congr 1
    ring
  simpa only [z,zero_add,e] using upper (residual d)

theorem forced (d : Table V) (h : ∀ i, deleted d i = 0) (x : Cube V) :
    d x = coefficient d * sign x := by
  have a := stable d
  simp [full,h] at a
  have b := Finset.single_le_sum (f := fun y => |residual d y|)
    (fun y _ => abs_nonneg _) (Finset.mem_univ x)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (show |residual d x| ≤ 0 by linarith))

end
end DeepThought.AgencyGap
