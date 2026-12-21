import RecordHold
namespace DeepThought.RecordBlank
open DeepThought.RecordDivergence DeepThought.RecordHold Real Finset
open scoped Classical
noncomputable section
variable {X A : Type} (F : Equiv.Perm X) (R C : X → A) (L : ℕ)
variable (fixed : ∀ x, R (F x) = R x)

include fixed in
theorem endpoint (x : X) (i : ℕ) (hi : i < L) (a : Holds F R C L (F^[i] x)) :
    C (F^[L] x) = R (F^[L] x) := by
  have e := a (L-i-1) (by omega)
  rw [← Function.iterate_add_apply,show L-i-1+1+i = L by omega] at e
  have r (n : ℕ) : R (F^[n] x) = R x := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',fixed,ih]
  rw [e,r,r L]

include fixed in
theorem reserve (hL : 0 < L) (x : X) :
    flag (Stay F R C L x) + ∑ i ∈ range L, flag (Change F R C L (F^[i] x)) ≤
      flag (C (F^[L] x) = R (F^[L] x)) := by
  by_cases e : C (F^[L] x) = R (F^[L] x)
  · rw [show flag (C (F^[L] x) = R (F^[L] x)) = 1 by simp [flag,e]]
    exact packing F R C L false (by simp) x
  have none (i : ℕ) (hi : i < L) : ¬ Holds F R C L (F^[i] x) :=
    fun a => e (endpoint F R C L fixed x i hi a)
  have s : ¬ Stay F R C L x := fun a => none 0 hL a.1
  have b (i : ℕ) (hi : i ∈ range L) : ¬ Change F R C L (F^[i] x) :=
    fun a => none i (mem_range.mp hi) a.1
  rw [sum_eq_zero (fun i hi => by simp [flag,b i hi])]
  simp [flag,s,e]

variable [Fintype X]
theorem shift (Q : X → ℝ) (inv : ∀ x, Q (F x) = Q x) (B : X → Prop) (i : ℕ) :
    ∑ x, Q x * flag (B (F^[i] x)) = mass Q B := by
  have hi (x : X) : Q (F^[i] x) = Q x := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply',inv,ih]
  unfold mass
  rw [← Equiv.sum_comp (F^i) (fun x => Q x * flag (B x))]
  apply sum_congr rfl
  intro x _
  change _ = Q (F^[i] x) * _
  rw [hi]; rfl

include fixed in
theorem capacity (hL : 0 < L) (Q : X → ℝ) (pos : ∀ x, 0 < Q x)
    (inv : ∀ x, Q (F x) = Q x) :
    mass Q (Stay F R C L) + L * mass Q (Change F R C L) ≤ mass Q (fun x => C x = R x) := by
  have h := sum_le_sum (s := univ) (fun x _ => mul_le_mul_of_nonneg_left
    (reserve F R C L fixed hL x) (pos x).le)
  simp only [mul_add,Finset.mul_sum,sum_add_distrib] at h
  rw [Finset.sum_comm (s := univ) (t := range L)] at h
  simp_rw [shift F Q inv (Change F R C L)] at h
  rw [← shift F Q inv (fun x => C x = R x) L]
  simpa [mass] using h

def supportWeight (P : X → ℝ) (x : X) :=
  flag (P x ≠ 0) * (if C x = R x then 1 else (L:ℝ))

include fixed in
theorem restricted (hL : 0 < L) (P Q : X → ℝ) (pos : ∀ x, 0 < Q x)
    (inv : ∀ x, Q (F x) = Q x) (ok : ∀ x, P x ≠ 0 → Holds F R C L x) :
    ∑ x, Q x * supportWeight R C L P x ≤ mass Q (fun x => C x = R x) := by
  apply le_trans _ (capacity F R C L fixed hL Q pos inv)
  unfold mass
  rw [Finset.mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  by_cases z : P x = 0
  · have := pos x
    have nn (p : Prop) : 0 ≤ flag p := by unfold flag; split <;> norm_num
    rw [show supportWeight R C L P x = 0 by simp [supportWeight,flag,z],mul_zero]
    exact add_nonneg (mul_nonneg this.le (nn _)) (mul_nonneg (by positivity)
      (mul_nonneg this.le (nn _)))
  by_cases e : C x = R x <;> simp [supportWeight,flag,z,Stay,Change,ok x z,e,mul_comm]

theorem pricing (P Q g : X → ℝ) (hp : ∀ x, 0 ≤ P x) (hq : ∀ x, 0 < Q x)
    (p1 : ∑ x, P x = 1) (hg : ∀ x, 0 < g x)
    (budget : ∑ x, Q x * (flag (P x ≠ 0) * g x) ≤ 1) :
    ∑ x, P x * log (g x) ≤ KL P Q := by
  have per (x : X) : P x * log (g x) + P x - Q x * (flag (P x ≠ 0) * g x) ≤
      term (P x) (Q x) := by
    by_cases e : P x = 0
    · simp [term,flag,e]
    simpa [flag,e] using tangent (hp x) (hq x) (hg x)
  have h := sum_le_sum (s := univ) (fun x _ => per x)
  rw [sum_sub_distrib,sum_add_distrib,p1] at h
  unfold KL
  linarith

include fixed in
theorem informed (hL : 0 < L) (P Q : X → ℝ) (hp : ∀ x, 0 ≤ P x) (hq : ∀ x, 0 < Q x)
    (p1 : ∑ x, P x = 1) (inv : ∀ x, Q (F x) = Q x)
    (ok : ∀ x, P x ≠ 0 → Holds F R C L x) (m : ℝ) (hm : 0 < m)
    (chance : m * mass Q (fun x => C x = R x) = 1) :
    log m + mass P (fun x => C x ≠ R x) * log L ≤ KL P Q := by
  let g := fun x => m * (if C x = R x then 1 else (L:ℝ))
  have hn : 0 < (L:ℝ) := by exact_mod_cast hL
  have b : ∑ x, Q x * (flag (P x ≠ 0) * g x) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (restricted F R C L fixed hL P Q hq inv ok) hm.le
    rw [chance,Finset.mul_sum] at h
    apply le_trans _ h
    apply sum_le_sum
    intro x _
    unfold g supportWeight
    exact le_of_eq (by ring)
  have e (x : X) : P x * log (g x) = P x * log m + P x * flag (C x ≠ R x) * log L := by
    by_cases a : C x = R x
    · simp [g,a,flag]
    simp [g,a,flag,Real.log_mul hm.ne' hn.ne',mul_add]
  have h := pricing P Q g hp hq p1 (by intro x; unfold g; split <;> positivity) b
  simp_rw [e] at h
  rw [sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,p1,one_mul] at h
  exact h

include fixed in
theorem blind (hL : 0 < L) (P Q : X → ℝ) (hp : ∀ x, 0 ≤ P x) (hq : ∀ x, 0 < Q x)
    (p1 : ∑ x, P x = 1) (inv : ∀ x, Q (F x) = Q x)
    (ok : ∀ x, P x ≠ 0 → Holds F R C L x) (m : ℝ) (hm : 1 ≤ m)
    (chance : m * mass Q (fun x => C x = R x) = 1)
    (ind : m * mass Q (fun x => P x ≠ 0 ∧ C x = R x) = mass Q (fun x => P x ≠ 0)) :
    log (1 + (m-1)*L) ≤ KL P Q := by
  have h := mul_le_mul_of_nonneg_left (restricted F R C L fixed hL P Q hq inv ok)
    (show 0 ≤ m by linarith)
  rw [chance] at h
  have e (x : X) : Q x * supportWeight R C L P x =
      L * (Q x * flag (P x ≠ 0)) + (1-(L:ℝ)) * (Q x * flag (P x ≠ 0 ∧ C x = R x)) := by
    by_cases a : P x = 0
    · simp [a,supportWeight,flag]
    by_cases b : C x = R x <;> simp [a,b,supportWeight,flag] <;> ring
  simp_rw [e] at h
  rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at h
  let w := 1 + (m-1)*L
  have hw : 0 < w := by unfold w; have := sub_nonneg.mpr hm; positivity
  have b : ∑ x, Q x * (flag (P x ≠ 0) * w) ≤ 1 := by
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul]
    unfold w
    unfold mass at ind
    linarith [congrArg (fun t : ℝ => (1-(L:ℝ))*t) ind]
  have g := pricing P Q (fun _ => w) hp hq p1 (fun _ => hw) b
  rw [← Finset.sum_mul,p1,one_mul] at g
  exact g

end
end DeepThought.RecordBlank
