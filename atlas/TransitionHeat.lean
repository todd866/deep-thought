import TransitionErrors
namespace DeepThought.TransitionHeat
open Finset Real DeepThought.ReuseEntropy DeepThought.TransitionErrors
noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y]
def rel (q p : X → ℝ) := negH q - ∑ x, q x * log (p x)

theorem strict (q p : X → ℝ) (hq : ∀ x, 0 ≤ q x) (hp : ∀ x, 0 ≤ p x)
    (supp : ∀ x, 0 < q x → 0 < p x) (massEq : ∑ x, p x = ∑ x, q x)
    (ne : q ≠ p) : 0 < rel q p := by
  have lt (x : X) (diff : q x ≠ p x) :
      q x * log (p x) < q x * log (q x) + (p x - q x) := by
    rcases (hq x).eq_or_lt with z|h
    · have pos := lt_of_le_of_ne (hp x) (by rw [z]; exact diff)
      simpa [← z] using pos
    have b := supp x h
    have t := mul_lt_mul_of_pos_left (log_lt_sub_one_of_pos (div_pos b h)
      (fun e => diff ((div_eq_one_iff_eq h.ne').mp e).symm)) h
    rw [log_div b.ne' h.ne',mul_sub,mul_sub,mul_div_cancel₀ _ h.ne'] at t
    linarith
  obtain ⟨x,hx⟩ := Function.ne_iff.mp ne
  have le (i : X) (_ : i ∈ (univ : Finset X)) :
      q i * log (p i) ≤ q i * log (q i) + (p i - q i) := by
    by_cases e : q i = p i
    · simp [e]
    exact (lt i e).le
  have h := sum_lt_sum le ⟨x,mem_univ x,lt x hx⟩
  unfold rel negH
  rw [sum_add_distrib,sum_sub_distrib,massEq,sub_self,add_zero] at h
  exact sub_pos.mpr h

variable [DecidableEq X] [DecidableEq Y]
theorem pair (p : X × Y → ℝ) (hp : ∀ x, 0 ≤ p x) (one : ∑ x, p x = 1) :
    negH (marginal p Prod.fst) + negH (marginal p Prod.snd) ≤ negH p := by
  let a := marginal p Prod.fst
  let b := marginal p Prod.snd
  have ha (x : X × Y) : p x ≤ a x.1 := weight p hp Prod.fst x
  have hb (x : X × Y) : p x ≤ b x.2 := weight p hp Prod.snd x
  have g := gibbs p (fun x => a x.1 * b x.2) hp
    (fun x => mul_nonneg ((hp x).trans (ha x)) ((hp x).trans (hb x)))
    (fun x h => mul_pos (h.trans_le (ha x)) (h.trans_le (hb x))) (by
      rw [Fintype.sum_prod_type]
      simp [← mul_sum,a,b,mass,one])
  refine le_trans (le_of_eq ?_) g
  unfold negH
  rw [average p Prod.fst (fun x => log (a x)),average p Prod.snd (fun y => log (b y)),← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rcases (hp x).eq_or_lt with z|h
  · simp [← z]
  rw [log_mul (h.trans_le (ha x)).ne' (h.trans_le (hb x)).ne',mul_add]

theorem errorBound (r : Reader X) (n : ℕ) (b : Bool) (p : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (one : ∑ x, p x = 1) :
    deficit (marginal (law r n b p) Prod.fst) ≤
      negH p - negH (marginal (law r n b p) Prod.snd) := by
  have h := pair (law r n b p) (fun x => div_nonneg (hp _) (by positivity))
    (outputMass p (encode r n b).symm one)
  unfold law at *
  rw [conserve p _ one] at h
  unfold deficit Tape
  linarith

-- Initial hardware law is a product with a strictly positive Gibbs bath.
-- Cost is dimensionless energy βE. The register can have zero probabilities.
structure Thermal (p : X × Y → ℝ) (cost : Y → ℝ) : Prop where
  pos : ∀ z, 0 ≤ p z
  one : ∑ z, p z = 1
  bath : ∃ c : ℝ, ∀ z : X × Y,
    p z = marginal p Prod.fst z.1 * exp (c - cost z.2)

def energy (p : X × Y → ℝ) (cost : Y → ℝ) := ∑ z, p z * cost z.2

omit [DecidableEq Y] in
theorem support (p q : X × Y → ℝ) (cost : Y → ℝ) (init : Thermal p cost)
    (hq : ∀ z, 0 ≤ q z) (back : marginal q Prod.fst = marginal p Prod.fst)
    (z : X × Y) (h : 0 < q z) : 0 < p z := by
  obtain ⟨c,t⟩ := init.bath
  rw [t z,← back]
  exact mul_pos (h.trans_le (weight q hq Prod.fst z)) (exp_pos _)

omit [DecidableEq Y] in
theorem balance (p q : X × Y → ℝ) (cost : Y → ℝ) (init : Thermal p cost)
    (hq : ∀ z, 0 ≤ q z) (one : ∑ z, q z = 1)
    (back : marginal q Prod.fst = marginal p Prod.fst) :
    energy q cost - energy p cost = negH p - negH q + rel q p := by
  obtain ⟨c,t⟩ := init.bath
  have cross (w : X × Y → ℝ) (hw : ∀ z, 0 ≤ w z) (norm : ∑ z, w z = 1)
      (e : marginal w Prod.fst = marginal p Prod.fst) :
      ∑ z, w z * log (p z) = negH (marginal p Prod.fst) + c - energy w cost := by
    have a := average w Prod.fst (fun x => log (marginal p Prod.fst x))
    rw [e] at a
    have u (z : X × Y) : w z * log (p z) =
        w z * log (marginal p Prod.fst z.1) + w z * c - w z * cost z.2 := by
      rcases (hw z).eq_or_lt with h|h
      · simp [← h]
      have v := h.trans_le (weight w hw Prod.fst z)
      rw [e] at v
      rw [t z,log_mul v.ne' (exp_pos _).ne',log_exp]
      ring
    simp_rw [u,sum_sub_distrib,sum_add_distrib,← sum_mul,norm,one_mul,← a]
    rfl
  have h := cross p init.pos init.one rfl
  have j := cross q hq one back
  unfold rel negH
  linarith

variable (r : Reader (X × Y)) (n : ℕ) (b : Bool) (p : X × Y → ℝ) (cost : Y → ℝ)
def finalLaw := marginal (law r n b p) Prod.snd
def gain := deficit (marginal (law r n b p) Prod.fst)
def heat := energy (finalLaw r n b p) cost - energy p cost

theorem ledger (init : Thermal p cost)
    (back : marginal (finalLaw r n b p) Prod.fst = marginal p Prod.fst) :
    gain r n b p + rel (finalLaw r n b p) p ≤ heat r n b p cost ∧
    (0 < gain r n b p → gain r n b p < heat r n b p cost) := by
  let q := finalLaw r n b p
  have hq (z : X × Y) : 0 ≤ q z :=
    sum_nonneg fun _ _ => ite_nonneg (div_nonneg (init.pos _) (by positivity)) le_rfl
  have one : ∑ z, q z = 1 := (mass _ _).trans (outputMass p _ init.one)
  have eq : heat r n b p cost = negH p - negH q + rel q p :=
    balance p q cost init hq one back
  have bound : gain r n b p ≤ negH p - negH q := errorBound r n b p init.pos init.one
  constructor
  · rw [eq]
    exact add_le_add bound le_rfl
  intro g
  have ne : q ≠ p := by
    intro e
    rw [e] at bound
    linarith
  have pos := strict q p hq init.pos (support p q cost init hq back) (init.one.trans one.symm) ne
  linarith
end
end DeepThought.TransitionHeat
