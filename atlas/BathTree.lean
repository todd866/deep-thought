import BathOptimum
namespace DeepThought.BathTree
open Finset Real SyncBudget SyncBath
open scoped Classical
noncomputable section
variable (K d : ℕ) (r : ℝ)
abbrev Node := Fin (K^(d+1))
def weight (b : ℕ) : ℝ := if b = 0 then r else 1 / (K:ℝ)^Nat.log K b
def norm : ℝ := r + (d+1 : ℝ)*((K:ℝ)-1)
def law (b : Node K d) := weight K r b.val / norm K d r

variable (hk : 1 < K)
include hk in
theorem total (j : ℕ) :
    ∑ b ∈ range (K^j), weight K r b = r + (j:ℝ)*((K:ℝ)-1) := by
  induction j with
  | zero => simp [weight]
  | succ j ih =>
    have p : 0 < K := by omega
    have le : K^j ≤ K^(j+1) := Nat.pow_le_pow_right p (by omega)
    rw [← sum_range_add_sum_Ico _ le,ih]
    have step : ∑ b ∈ Ico (K^j) (K^(j+1)), weight K r b =
        ∑ _b ∈ Ico (K^j) (K^(j+1)), 1 / (K:ℝ)^j := by
      apply sum_congr rfl
      intro b hb
      obtain ⟨a,c⟩ := mem_Ico.mp hb
      have z : b ≠ 0 := (lt_of_lt_of_le (pow_pos p j) a).ne'
      simp [weight,z,Nat.log_eq_of_pow_le_of_lt_pow a c]
    rw [step,sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.cast_sub le]
    push_cast
    rw [pow_succ]
    field_simp
    ring

include hk in
theorem normPos (hr : 1 ≤ r) : 0 < norm K d r := by
  have a : (1:ℝ) < K := by exact_mod_cast hk
  unfold norm
  have b : 0 < r := by linarith
  have c : 0 < (K:ℝ)-1 := by linarith
  positivity

include hk in
theorem normalized (hr : 1 ≤ r) : ∑ b, law K d r b = 1 := by
  unfold law
  rw [← sum_div,Fin.sum_univ_eq_sum_range,total K r hk]
  push_cast
  exact div_self (normPos K d r hk hr).ne'

def pick : Node K d ↪ Fin K × Node K d where
  toFun b := (⟨b.val%K,Nat.mod_lt _ (by omega)⟩,⟨b.val/K,by
    have := Nat.div_le_self b.val K
    exact lt_of_le_of_lt this b.isLt⟩)
  inj' := by
    intro a b eq
    have u := congrArg (fun x : Fin K × Node K d => x.1.val + K*x.2.val) eq
    exact Fin.ext ((Nat.mod_add_div a.val K).symm.trans (u.trans (Nat.mod_add_div b.val K)))

include hk in
theorem leaf (x : Fin K × Node K d) (miss : x ∉ Set.range (pick K d hk)) :
    law K d r x.2 = 1/(K:ℝ)^d / norm K d r := by
  have p : 0 < K := by omega
  have a : K^d ≤ x.2.val := by
    by_contra! l
    have z : x.1.val+K*x.2.val < K^(d+1) := by
      have iden := pow_succ' K d
      have u := Nat.mul_le_mul_left K l
      rw [Nat.mul_succ] at u
      omega
    apply miss
    refine ⟨⟨_,z⟩,Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩
    · change (x.1.val+K*x.2.val)%K = x.1.val
      simp [Nat.mod_eq_of_lt x.1.isLt]
    · change (x.1.val+K*x.2.val)/K = x.2.val
      rw [Nat.add_mul_div_left _ _ p,Nat.div_eq_of_lt x.1.isLt,zero_add]
  have z : x.2.val ≠ 0 := (lt_of_lt_of_le (pow_pos p d) a).ne'
  simp [law,weight,z,Nat.log_eq_of_pow_le_of_lt_pow a x.2.isLt]

include hk in
theorem budget (hr : 1 ≤ r) (hrk : r ≤ K) (b : Node K d) :
    law K d r (pick K d hk b).2 ≤ K * law K d r b := by
  unfold law
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (normPos K d r hk hr).le
  change weight K r (b.val/K) ≤ K * weight K r b.val
  have a : (1:ℝ) < K := by exact_mod_cast hk
  by_cases z : b.val = 0
  · simp only [z,Nat.zero_div,weight,ite_true]
    nlinarith
  by_cases l : b.val < K
  · have e : Nat.log K b.val = 0 := Nat.log_eq_of_pow_le_of_lt_pow (by simp; omega) (by simpa)
    simp [weight,z,Nat.div_eq_of_lt l,e,hrk]
  have pos : 0 < b.val/K := Nat.div_pos (by omega) (by omega)
  have t : 0 < Nat.log K b.val := by
    exact Nat.log_pos hk (by omega)
  simp only [weight,ite_eq_right pos.ne',ite_eq_right z,Nat.log_div_base]
  conv => rhs; rw [← Nat.sub_add_cancel t,pow_succ]
  have p : 0 < K := by omega
  apply le_of_eq
  field_simp

include hk in
theorem allowed (hr : 1 ≤ r) (b : Node K d) :
    0 < law K d r b ∧ law K d r b ≤ r / norm K d r ∧
    r / norm K d r ≤ (K:ℝ)^d * r * law K d r b := by
  have a : (1:ℝ) < K := by exact_mod_cast hk
  have p : 0 < (K:ℝ) := by linarith
  have q : 0 < r := by linarith
  have z := normPos K d r hk hr
  unfold law weight
  rw [← mul_div_assoc]
  refine ⟨?_,div_le_div_of_nonneg_right ?_ z.le,div_le_div_of_nonneg_right ?_ z.le⟩
  · split <;> positivity
  · split
    · exact le_rfl
    · exact le_trans (div_le_self zero_le_one (one_le_pow₀ a.le)) hr
  · split
    · exact le_mul_of_one_le_left q.le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ a.le) hr)
    · rename_i ne
      have le := Nat.log_lt_of_lt_pow ne b.isLt
      have v : (K:ℝ)^(Nat.log K b.val) ≤ (K:ℝ)^d := pow_le_pow_right₀ a.le (by omega)
      rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right v q.le]

include hk in
theorem attain {M : Type} [Finite M] {w L : ℕ} {sig : ℕ → ℕ}
    (R : Reader M w L K sig) (i : Fin L) (blank : M) (hw : 0 < w)
    (hr : 1 ≤ r) (hrk : r ≤ K) :
    ∃ (T : Equiv.Perm (M × Node K d)) (s : Finset (Fin K × Node K d)),
      (∀ x, x ∈ s ↔ (post R i T x).1 = blank) ∧
      (∀ x ∈ s, law K d r x.2 ≤ K * law K d r (post R i T x).2) ∧
      (K - mass (law K d r) s) * (1 + d + r/(K-1) : ℝ) = K := by
  obtain ⟨T,out,iffBlank,m⟩ := SyncBath.sharp R i blank (law K d r) hw (pick K d hk)
    (normalized K d r hk hr) _ (leaf K d r hk)
  refine ⟨T,univ.image (pick K d hk),?_,?_,?_⟩
  · intro x
    rw [iffBlank]
    simp
  · intro x hx
    obtain ⟨b,_,rfl⟩ := mem_image.mp hx
    rw [out]
    exact budget K d r hk hr hrk b
  · have zEq : mass (law K d r) (univ.image (pick K d hk)) =
        (K:ℝ) - (K-1:ℝ)*Fintype.card (Node K d)*(1/(K:ℝ)^d / norm K d r) := by
      convert m using 1
      congr 1
      ext
      simp
    rw [zEq,sub_sub_cancel]
    have a : (1:ℝ) < K := by exact_mod_cast hk
    have p : 0 < (K:ℝ) := by linarith
    have q : 0 < (K:ℝ)-1 := by linarith
    have z := normPos K d r hk hr
    simp only [Node,Fintype.card_fin,Nat.cast_pow]
    field_simp
    unfold norm
    ring
end
end DeepThought.BathTree
