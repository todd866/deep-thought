import Mathlib

namespace DeepThought.RecordDivergence
open Real
noncomputable section

def term (p q : ℝ) := p * log (p/q)

theorem tangent {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 < q) (hr : 0 < r) :
    p * log r + p - q*r ≤ term p q := by
  rcases hp.eq_or_lt with e|h
  · subst p; simp [term,mul_nonneg hq.le hr.le]
  have t := log_le_sub_one_of_pos (show 0 < r/(p/q) by positivity)
  rw [log_div hr.ne' (by positivity)] at t
  have a := mul_le_mul_of_nonneg_left t h.le
  rw [mul_sub,mul_sub,show p*(r/(p/q)) = q*r by field_simp] at a
  unfold term
  linarith

variable {I : Type}
theorem aggregate (S : Finset I) (p q : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i) :
    term (∑ i ∈ S, p i) (∑ i ∈ S, q i) ≤ ∑ i ∈ S, term (p i) (q i) := by
  have hn := Finset.sum_nonneg (s := S) (fun i _ => hp i)
  rcases hn.eq_or_lt with h|h
  · have z := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hp i)).mp h.symm
    have hz : ∑ i ∈ S, term (p i) (q i) = 0 := Finset.sum_eq_zero fun i hi => by simp [z i hi,term]
    rw [← h,hz]
    simp [term]
  · have ne : S.Nonempty := by
      by_contra! e
      simp [e] at h
    have hq' := Finset.sum_pos (fun i _ => hq i) ne
    let r := (∑ i ∈ S, p i)/(∑ i ∈ S, q i)
    have t := Finset.sum_le_sum (s := S) (fun i _ => tangent (hp i) (hq i) (show 0 < r from div_pos h hq'))
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,
      show (∑ i ∈ S, q i)*r = ∑ i ∈ S, p i from mul_div_cancel₀ _ hq'.ne',add_sub_cancel_right] at t
    exact t

variable {H M : Type} [Fintype H] [Fintype M] [DecidableEq H]
def hit (P : M → ℝ) (T : H → Equiv.Perm M) (D : M → H) :=
  ∑ a : H × M, if D (T a.1 a.2) = a.1 then P a.2 else 0

theorem chance (Q : M → ℝ) (T : H → Equiv.Perm M) (D : M → H)
    (hq : ∑ x, Q x = 1) (inv : ∀ h x, Q (T h x) = Q x) : hit Q T D = 1 := by
  unfold hit
  rw [Fintype.sum_prod_type]
  have e (h : H) : (∑ x, if D (T h x) = h then Q x else 0) =
      ∑ x, if D x = h then Q x else 0 := by
    simpa only [inv] using Equiv.sum_comp (T h) (fun x => if D x = h then Q x else 0)
  simp only [e]
  rw [Finset.sum_comm]
  simpa using hq

def KL (P Q : M → ℝ) := ∑ x, term (P x) (Q x)

theorem bound (P Q : M → ℝ) (T : H → Equiv.Perm M) (D : M → H)
    (hp : ∀ x, 0 ≤ P x) (hq : ∀ x, 0 < Q x)
    (p1 : ∑ x, P x = 1) (q1 : ∑ x, Q x = 1) (inv : ∀ h x, Q (T h x) = Q x) :
    term (hit P T D) 1 + term (Fintype.card H - hit P T D) (Fintype.card H - 1 : ℝ)
      ≤ Fintype.card H * KL P Q := by
  let ok := fun a : H × M => D (T a.1 a.2) = a.1
  let S := Finset.univ.filter ok
  let F := Finset.univ.filter (fun a => ¬ ok a)
  have succ (R : M → ℝ) : ∑ a ∈ S, R a.2 = hit R T D := by
    simp [S,Finset.sum_filter,hit,ok]
  have total (R : M → ℝ) : ∑ a : H × M, R a.2 = Fintype.card H * ∑ x, R x := by
    simp [Fintype.sum_prod_type]
  have fail (R : M → ℝ) (r : ∑ x, R x = 1) :
      ∑ a ∈ F, R a.2 = Fintype.card H - hit R T D := by
    have t := Finset.sum_filter_add_sum_filter_not Finset.univ ok (fun a => R a.2)
    change (∑ a ∈ S, R a.2) + (∑ a ∈ F, R a.2) = _ at t
    rw [succ,total,r] at t
    linarith
  have b (A : Finset (H × M)) := aggregate A (fun a => P a.2) (fun a => Q a.2)
    (fun a => hp a.2) (fun a => hq a.2)
  have c := add_le_add (b S) (b F)
  rw [succ,succ,fail P p1,fail Q q1,chance Q T D q1 inv] at c
  refine c.trans_eq ?_
  exact (Finset.sum_filter_add_sum_filter_not Finset.univ ok
    (fun a => term (P a.2) (Q a.2))).trans (total fun x => term (P x) (Q x))

def binary (s h : ℝ) := term s (1/h) + term (1-s) ((h-1)/h)

theorem accuracy [Nonempty H] (P Q : M → ℝ) (T : H → Equiv.Perm M) (D : M → H)
    (hp : ∀ x, 0 ≤ P x) (hq : ∀ x, 0 < Q x)
    (p1 : ∑ x, P x = 1) (q1 : ∑ x, Q x = 1) (inv : ∀ h x, Q (T h x) = Q x) :
    binary (hit P T D / Fintype.card H) (Fintype.card H) ≤ KL P Q := by
  let h : ℝ := Fintype.card H
  have pos : 0 < h := by unfold h; positivity
  have scale (x y : ℝ) : h * term (x/h) (y/h) = term x y := by
    unfold term
    rw [← mul_assoc,mul_div_cancel₀ _ pos.ne',div_div_div_cancel_right₀ pos.ne']
  apply le_of_mul_le_mul_left _ pos
  change h * binary (hit P T D / h) h ≤ _
  unfold binary
  rw [show 1 - hit P T D / h = (h-hit P T D)/h by rw [sub_div,div_self pos.ne'],
    mul_add,scale,scale]
  exact bound P Q T D hp hq p1 q1 inv

def mix (a : H) (s : ℝ) (i : H) := if i = a then s else (1-s)/((Fintype.card H:ℝ)-1)

theorem sumTwo (a : H) (u v : ℝ) :
    (∑ i : H, if i = a then u else v) = u + ((Fintype.card H:ℝ)-1)*v := by
  have e (i : H) : (if i = a then u else v) = (if i = a then u-v else 0) + v := by
    split <;> ring
  simp_rw [e]
  rw [Finset.sum_add_distrib]
  simp
  ring

theorem sharp (a : H) (s : ℝ) (hs : 0 ≤ s) (hu : s ≤ 1)
    (many : 1 < (Fintype.card H : ℝ)) (T : H → Equiv.Perm H) (ok : ∀ i, T i a = i) :
    (∀ i, 0 ≤ mix a s i) ∧ (∑ i, mix a s i) = 1 ∧
    hit (mix a s) T id / Fintype.card H = s ∧
    KL (mix a s) (fun _ => 1 / (Fintype.card H:ℝ)) = binary s (Fintype.card H) := by
  have p : 0 < (Fintype.card H:ℝ)-1 := by linarith
  have h : 0 < (Fintype.card H:ℝ) := by linarith
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    unfold mix
    split
    · exact hs
    · exact div_nonneg (sub_nonneg.mpr hu) p.le
  · unfold mix
    rw [sumTwo,mul_div_cancel₀ _ p.ne']
    ring
  · have eqhit (i x : H) : T i x = i ↔ x = a := by
      exact ⟨fun e => (T i).injective (e.trans (ok i).symm),fun e => e.symm ▸ ok i⟩
    unfold hit
    rw [Fintype.sum_prod_type]
    simp [eqhit,mix]
    field_simp
  · have e (i : H) : term (mix a s i) (1/(Fintype.card H:ℝ)) =
        if i = a then term s (1/(Fintype.card H:ℝ)) else
          term ((1-s)/((Fintype.card H:ℝ)-1)) (1/(Fintype.card H:ℝ)) := by
      unfold mix
      split <;> rfl
    unfold KL
    simp_rw [e]
    rw [sumTwo]
    unfold binary term
    rw [← mul_assoc,mul_div_cancel₀ _ p.ne']
    congr 3
    field_simp

def free (P E : M → ℝ) (τ : ℝ) := ∑ x, P x * (E x + τ * log (P x))

theorem gibbs (P Q E : M → ℝ) (τ c : ℝ)
    (hp : ∀ x, 0 ≤ P x) (hq : ∀ x, 0 < Q x)
    (p1 : ∑ x, P x = 1) (q1 : ∑ x, Q x = 1)
    (eq : ∀ x, E x + τ * log (Q x) = c) :
    free P E τ - free Q E τ = τ * KL P Q := by
  have e (x : M) : P x * (E x + τ * log (P x)) = P x * c + τ * term (P x) (Q x) := by
    rcases (hp x).eq_or_lt with h|h
    · simp [← h,term]
    · rw [← eq x,term,log_div h.ne' (hq x).ne']
      ring
  unfold free KL
  simp_rw [e,eq]
  rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,p1,q1,Finset.mul_sum]
  ring

theorem energyBound [Nonempty H] (P Q E : M → ℝ) (τ c : ℝ) (ht : 0 < τ)
    (T : H → Equiv.Perm M) (D : M → H)
    (hp : ∀ x, 0 ≤ P x) (hq : ∀ x, 0 < Q x)
    (p1 : ∑ x, P x = 1) (q1 : ∑ x, Q x = 1) (inv : ∀ h x, Q (T h x) = Q x)
    (eq : ∀ x, E x + τ * log (Q x) = c) :
    τ * binary (hit P T D / Fintype.card H) (Fintype.card H) ≤
      free P E τ - free Q E τ := by
  rw [gibbs P Q E τ c hp hq p1 q1 eq]
  exact mul_le_mul_of_nonneg_left (accuracy P Q T D hp hq p1 q1 inv) ht.le

theorem conditional (P Q : M → ℝ) (T : Equiv.Perm M) (inv : ∀ x, Q (T x) = Q x) :
    KL (P ∘ T.symm) Q = KL P Q := by
  unfold KL
  rw [← Equiv.sum_comp T (fun x => term ((P ∘ T.symm) x) (Q x))]
  simp [inv]

theorem perfect (h : ℝ) : binary 1 h = log h := by simp [binary,term]

end
end DeepThought.RecordDivergence
