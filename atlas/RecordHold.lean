import RecordDivergence
namespace DeepThought.RecordHold
open DeepThought.RecordDivergence Real Finset
open scoped Classical
noncomputable section
variable {X A : Type} (F : Equiv.Perm X) (R C : X → A) (L : ℕ)

def Holds (x : X) := ∀ j < L, C (F^[j+1] x) = R x
def Change (x : X) := Holds F R C L x ∧ C x ≠ R x
def Stay (x : X) := Holds F R C L x ∧ C x = R x
def window (stable : Bool) (L : ℕ) := if stable then L+1 else L

def flag (p : Prop) : ℝ := if p then 1 else 0

theorem exclusion (x : X) (h : Holds F R C L x) (k : ℕ) (pos : 0 < k) (lt : k < L) :
    ¬ Change F R C L (F^[k] x) := by
  rintro ⟨a,b⟩
  have e := h (k-1) (by omega)
  rw [Nat.sub_add_cancel pos] at e
  have f := a 0 (by omega)
  rw [← Function.iterate_add_apply,Nat.add_comm] at f
  exact b (e.trans ((h k lt).symm.trans f))

variable (stable : Bool)
variable (fixed : stable = true → ∀ x, R (F x) = R x)
include fixed in
theorem gap (x : X) (h : Holds F R C L x) (k : ℕ) (pos : 0 < k)
    (lt : k < window stable L) : ¬ Change F R C L (F^[k] x) := by
  by_cases t : stable = true
  · have same : R (F^[k] x) = R x := by
      clear pos lt
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply',fixed t,ih]
    simp [window,t] at lt
    have e := h (k-1) (by omega)
    rw [Nat.sub_add_cancel pos] at e
    exact fun bad => bad.2 (e.trans same.symm)
  exact exclusion F R C L x h k pos (by simpa [window,t] using lt)

include fixed in
theorem packing (x : X) :
    flag (Stay F R C L x) + ∑ i ∈ range (window stable L), flag (Change F R C L (F^[i] x)) ≤ 1 := by
  by_cases s : Stay F R C L x
  · have none (i : ℕ) (hi : i ∈ range (window stable L)) : ¬ Change F R C L (F^[i] x) := by
      by_cases z : i = 0
      · subst i; exact fun h => h.2 s.2
      exact gap F R C L stable fixed x s.1 i (by omega) (mem_range.mp hi)
    rw [sum_eq_zero (fun i hi => by simp [flag,none i hi])]
    simp [flag,s]
  let B := (range (window stable L)).filter fun i => Change F R C L (F^[i] x)
  have no (i j : ℕ) (a : i ∈ B) (b : j ∈ B) (lt : i < j) : False := by
    have hj := mem_range.mp (mem_filter.mp b).1
    apply gap F R C L stable fixed (F^[i] x) (mem_filter.mp a).2.1 (j-i) (by omega) (by omega)
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel lt.le]
    exact (mem_filter.mp b).2
  have small : B.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj =>
    le_antisymm (le_of_not_gt (no j i hj hi)) (le_of_not_gt (no i j hi hj))
  unfold flag
  rw [ite_eq_right s,zero_add,← sum_filter]
  simpa [B] using (show (B.card : ℝ) ≤ 1 by exact_mod_cast small)

variable [Fintype X]
def mass (Q : X → ℝ) (P : X → Prop) := ∑ x, Q x * flag (P x)

include fixed in
theorem capacity (Q : X → ℝ) (pos : ∀ x, 0 < Q x) (norm : ∑ x, Q x = 1)
    (inv : ∀ x, Q (F x) = Q x) :
    mass Q (Stay F R C L) + (window stable L : ℝ) * mass Q (Change F R C L) ≤ 1 := by
  have e (i : ℕ) : ∑ x, Q x * flag (Change F R C L (F^[i] x)) =
      mass Q (Change F R C L) := by
    have hi (x : X) : Q (F^[i] x) = Q x := by
      induction i with
      | zero => rfl
      | succ i ih => rw [Function.iterate_succ_apply',inv,ih]
    change _ = ∑ x, Q x * flag (Change F R C L x)
    rw [← Equiv.sum_comp (F^i) (fun x => Q x * flag (Change F R C L x))]
    apply sum_congr rfl
    intro x _
    change _ = Q (F^[i] x) * _
    rw [hi]; rfl
  have h := sum_le_sum (s := univ) (fun x _ => mul_le_mul_of_nonneg_left
    (packing F R C L stable fixed x) (pos x).le)
  simp only [mul_add,Finset.mul_sum,mul_one,sum_add_distrib,norm] at h
  rw [Finset.sum_comm (s := univ) (t := range (window stable L))] at h
  simp_rw [e] at h
  simpa [mass] using h

def tilt (Q : X → ℝ) (x : X) :=
  Q x * flag (Stay F R C L x) + (window stable L : ℝ) * (Q x * flag (Change F R C L x))

omit [Fintype X] in
theorem charge (hL : 0 < L) (P Q : X → ℝ) (hp : ∀ x, 0 ≤ P x) (hq : ∀ x, 0 < Q x)
    (ok : ∀ x, P x ≠ 0 → Holds F R C L x) (x : X) :
    P x * flag (C x ≠ R x) * log (window stable L) + P x - tilt F R C L stable Q x ≤ term (P x) (Q x) := by
  by_cases z : P x = 0
  · have h : 0 ≤ tilt F R C L stable Q x := by
      unfold tilt flag
      have := hq x
      split_ifs <;> positivity
    simpa [z,term] using h
  have a := ok x z
  by_cases b : C x = R x
  · simpa [tilt,Stay,Change,flag,a,b] using tangent (hp x) (hq x) (show (0:ℝ) < 1 by norm_num)
  have t := tangent (hp x) (hq x) (show 0 < (window stable L:ℝ) by exact_mod_cast (show 0 < window stable L by unfold window; split <;> omega))
  simpa [tilt,Stay,Change,flag,a,b,mul_comm (Q x) (window stable L:ℝ)] using t

include fixed in
theorem preparation (hL : 0 < L) (P Q : X → ℝ) (hp : ∀ x, 0 ≤ P x) (hq : ∀ x, 0 < Q x)
    (p1 : ∑ x, P x = 1) (q1 : ∑ x, Q x = 1) (inv : ∀ x, Q (F x) = Q x)
    (ok : ∀ x, P x ≠ 0 → Holds F R C L x) :
    mass P (fun x => C x ≠ R x) * log (window stable L) ≤ KL P Q := by
  have a := sum_le_sum (s := univ) (fun x _ => charge F R C L stable hL P Q hp hq ok x)
  rw [sum_sub_distrib,sum_add_distrib,← Finset.sum_mul,p1] at a
  have b : ∑ x, tilt F R C L stable Q x ≤ 1 := by
    unfold tilt
    rw [sum_add_distrib,← Finset.mul_sum]
    exact capacity F R C L stable fixed Q hq q1 inv
  unfold mass KL
  linarith

theorem equality (Q : X → ℝ) (hq : ∀ x, 0 < Q x) :
    KL (tilt F R C L stable Q) Q = mass (tilt F R C L stable Q) (fun x => C x ≠ R x) * log (window stable L) := by
  unfold KL mass
  rw [Finset.sum_mul]
  apply sum_congr rfl
  intro x _
  by_cases a : Holds F R C L x
  · by_cases b : C x = R x
    · simp [term,tilt,Stay,Change,flag,a,b,(hq x).ne']
    simp [term,tilt,Stay,Change,flag,a,b,mul_div_cancel_right₀ _ (hq x).ne']
  simp [term,tilt,Stay,Change,flag,a]

include fixed in
theorem energy (hL : 0 < L) (P Q E : X → ℝ) (τ c : ℝ) (ht : 0 ≤ τ)
    (hp : ∀ x, 0 ≤ P x) (hq : ∀ x, 0 < Q x)
    (p1 : ∑ x, P x = 1) (q1 : ∑ x, Q x = 1) (inv : ∀ x, Q (F x) = Q x)
    (eq : ∀ x, E x + τ * log (Q x) = c) (ok : ∀ x, P x ≠ 0 → Holds F R C L x) :
    τ * (mass P (fun x => C x ≠ R x) * log (window stable L)) ≤
      free P E τ - free Q E τ := by
  rw [gibbs P Q E τ c hp hq p1 q1 eq]
  exact mul_le_mul_of_nonneg_left (preparation F R C L stable fixed hL P Q hp hq p1 q1 inv ok) ht

end
end DeepThought.RecordHold
