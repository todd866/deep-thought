import Mathlib
namespace DeepThought.ReuseEntropy
open Finset Real
noncomputable section
variable {X B R I : Type} [Fintype X] [Fintype B] [Fintype R] [Fintype I]
  [DecidableEq B] [DecidableEq I] [DecidableEq R]

def marginal (p : X → ℝ) (f : X → B) (b : B) := ∑ x, if f x = b then p x else 0
def negH (p : X → ℝ) := ∑ x, p x * log (p x)
def deficit (p : X → ℝ) := log (Fintype.card X) + negH p

theorem average (p : X → ℝ) (f : X → B) (g : B → ℝ) :
    ∑ b, marginal p f b * g b = ∑ x, p x * g (f x) := by
  simp only [marginal,sum_mul]
  rw [sum_comm]
  simp [ite_mul]

theorem mass (p : X → ℝ) (f : X → B) :
    ∑ b, marginal p f b = ∑ x, p x := by
  simpa using average p f (fun _ => 1)

omit [Fintype B] in
theorem weight (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (f : X → B) (x : X) :
    p x ≤ marginal p f (f x) := by
  unfold marginal
  have h := single_le_sum (s := univ) (f := fun y => if f y = f x then p y else 0)
    (fun y _ => ite_nonneg (hp y) le_rfl) (mem_univ x)
  simpa using h

theorem gibbs (p q : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (support : ∀ x, 0 < p x → 0 < q x) (eq : ∑ x, q x = ∑ x, p x) :
    ∑ x, p x * log (q x) ≤ negH p := by
  have h : ∀ x, p x * log (q x) ≤ p x * log (p x) + (q x - p x) := by
    intro x
    rcases (hp x).eq_or_lt with a|a
    · simpa [← a] using hq x
    have b := support x a
    have t := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos b a)) a.le
    rw [log_div b.ne' a.ne',mul_sub,mul_sub,mul_div_cancel₀ _ a.ne'] at t
    linarith
  simpa [sum_add_distrib,sum_sub_distrib,eq,negH] using sum_le_sum (s := univ) (fun x _ => h x)

theorem nonneg (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (one : ∑ x, p x = 1) [Nonempty X] :
    0 ≤ deficit p := by
  have c : (0:ℝ) < Fintype.card X := by positivity
  have g := gibbs p (fun _ => (Fintype.card X : ℝ)⁻¹) hp (fun _ => by positivity)
    (fun _ _ => by positivity) (by simp [one,c.ne'])
  rw [← sum_mul,one,one_mul,log_inv] at g
  unfold deficit
  linarith

abbrev Space (I B R : Type) := (I → B) × R
def block (i : I) (x : Space I B R) := x.1 i

theorem split (p : Space I B R → ℝ) (hp : ∀ x, 0 ≤ p x) (one : ∑ x, p x = 1) :
    (∑ i, negH (marginal p (block i))) + negH (marginal p Prod.snd) ≤ negH p := by
  let a := fun i => marginal p (block i)
  let b := marginal p Prod.snd
  let q := fun x : Space I B R => (∏ i, a i (x.1 i)) * b x.2
  have pos (x : Space I B R) (h : 0 < p x) (i : I) : 0 < a i (x.1 i) :=
    h.trans_le (weight p hp (block i) x)
  have last (x : Space I B R) (h : 0 < p x) : 0 < b x.2 :=
    h.trans_le (weight p hp Prod.snd x)
  have g := gibbs p q hp
    (fun x => mul_nonneg (prod_nonneg fun i _ => (hp x).trans (weight p hp (block i) x))
      ((hp x).trans (weight p hp Prod.snd x)))
    (fun x h => mul_pos (prod_pos fun i _ => pos x h i) (last x h)) (by
      unfold q
      rw [Fintype.sum_prod_type]
      simp_rw [← mul_sum,show ∑ r, b r = 1 from (mass p Prod.snd).trans one,mul_one]
      rw [← Fintype.prod_sum (κ := fun _ : I => B) a]
      simp [a,mass,one])
  refine le_trans (le_of_eq ?_) g
  have av {Y : Type} [Fintype Y] [DecidableEq Y] (f : Space I B R → Y) :
      negH (marginal p f) = ∑ x, p x * log (marginal p f (f x)) :=
    average p f (fun y => log (marginal p f y))
  simp_rw [av]
  rw [sum_comm,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rcases (hp x).eq_or_lt with h|h
  · simp [← h]
  unfold q
  rw [log_mul (prod_pos fun i _ => pos x h i).ne' (last x h).ne',
    log_prod (fun i _ => (pos x h i).ne'),mul_add,mul_sum]
  rfl

variable [Nonempty B]
def output (r : R → ℝ) (T : Equiv.Perm (Space I B R)) (x : Space I B R) :=
  r (T x).2 / Fintype.card (I → B)

omit [DecidableEq B] [DecidableEq R] in
theorem outputMass (r : R → ℝ) (T : Equiv.Perm (Space I B R)) (hr : ∑ s, r s = 1) :
    ∑ x, output r T x = 1 := by
  unfold output
  rw [Equiv.sum_comp T (fun x => r x.2 / Fintype.card (I → B)),Fintype.sum_prod_type]
  simp [← sum_div,hr]

omit [DecidableEq B] [DecidableEq R] in
theorem conserve (r : R → ℝ) (T : Equiv.Perm (Space I B R)) (hr : ∑ s, r s = 1) :
    negH (output r T) = negH r - log (Fintype.card (I → B)) := by
  let m : ℝ := Fintype.card (I → B)
  have hm : 0 < m := by unfold m; positivity
  let f := fun s => r s / m * log (r s / m)
  change ∑ x, f (T x).2 = _
  rw [Equiv.sum_comp T (fun x => f x.2),Fintype.sum_prod_type]
  change (∑ _ : I → B, ∑ s, f s) = _
  rw [sum_const,card_univ,nsmul_eq_mul]
  change m * ∑ s, f s = negH r - log m
  have h (s : R) : m * f s = r s * log (r s) - r s * log m := by
    unfold f
    by_cases z : r s = 0
    · simp [z]
    rw [log_div z hm.ne',← mul_assoc,mul_div_cancel₀ _ hm.ne',mul_sub]
  simp_rw [mul_sum,h,sum_sub_distrib,← sum_mul,hr,one_mul,negH]

theorem budget (r : R → ℝ) (T : Equiv.Perm (Space I B R))
    (hp : ∀ s, 0 ≤ r s) (hr : ∑ s, r s = 1) :
    (∑ i, deficit (marginal (output r T) (block i))) +
      deficit (marginal (output r T) Prod.snd) ≤ deficit r := by
  have h := split (output r T) (fun x => div_nonneg (hp _) (by positivity)) (outputMass r T hr)
  rw [conserve r T hr,Fintype.card_fun,Nat.cast_pow,log_pow] at h
  unfold deficit
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
  linarith

theorem restored (r : R → ℝ) (T : Equiv.Perm (Space I B R))
    (hp : ∀ s, 0 ≤ r s) (hr : ∑ s, r s = 1)
    (back : marginal (output r T) Prod.snd = r) (i : I) :
    deficit (marginal (output r T) (block i)) = 0 := by
  have h := budget r T hp hr
  rw [back] at h
  have nn (j : I) : 0 ≤ deficit (marginal (output r T) (block j)) :=
    nonneg _ (fun _ => sum_nonneg fun _ _ => ite_nonneg (div_nonneg (hp _) (by positivity)) le_rfl)
      ((mass _ _).trans (outputMass r T hr))
  exact le_antisymm ((single_le_sum (fun j _ => nn j) (mem_univ i)).trans (by linarith)) (nn i)

omit [DecidableEq B] in
/-- The register marginal determines the squared displacement of the full law. -/
theorem displacement (r : R → ℝ) (T : Equiv.Perm (Space I B R)) :
    ∑ x, (output r T x - r x.2 / Fintype.card (I → B))^2 =
    2 * ∑ s, (r s - marginal (output r T) Prod.snd s) * (r s / Fintype.card (I → B)) := by
  let g := fun s => r s / Fintype.card (I → B)
  have inv : ∑ x, (output r T x)^2 = ∑ x : Space I B R, (g x.2)^2 :=
    Equiv.sum_comp T (fun x => (g x.2)^2)
  have diag : ∑ x : Space I B R, (g x.2)^2 = ∑ s, r s * g s := by
    rw [Fintype.sum_prod_type]
    change (∑ _ : I → B, ∑ s, (g s)^2) = _
    rw [sum_const,card_univ,nsmul_eq_mul,mul_sum]
    apply sum_congr rfl
    intro s _
    have c : (Fintype.card (I → B) : ℝ) ≠ 0 := by positivity
    rw [sq,← mul_assoc,show (Fintype.card (I → B) : ℝ) * g s = r s from mul_div_cancel₀ _ c]
  change ∑ x, (output r T x - g x.2)^2 = 2 * ∑ s, (r s - marginal (output r T) Prod.snd s) * g s
  simp_rw [sub_sq,sub_mul,mul_assoc (2 : ℝ),sum_add_distrib,sum_sub_distrib,← mul_sum]
  rw [average (output r T) Prod.snd g,inv,diag]
  ring

omit [DecidableEq B] in
theorem unchanged (r : R → ℝ) (T : Equiv.Perm (Space I B R))
    (back : marginal (output r T) Prod.snd = r) (x : Space I B R) :
    output r T x = r x.2 / Fintype.card (I → B) := by
  have d := displacement r T
  simp only [back,sub_self,zero_mul,sum_const_zero,mul_zero] at d
  have h := (sum_eq_zero_iff_of_nonneg (fun y _ => sq_nonneg _)).mp d x (mem_univ x)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp h)

/-- The same bit controls every channel. The map is its own inverse. -/
def drive (J : Type) : Equiv.Perm (Space J Bool Bool) where
  toFun x := (fun i => x.1 i ^^ x.2, x.2)
  invFun x := (fun i => x.1 i ^^ x.2, x.2)
  left_inv x := by ext i <;> simp
  right_inv x := by ext i <;> simp

theorem keep (J : Type) (t : ℕ) (x : Space J Bool Bool) :
    ((drive J ^ t) x).2 = x.2 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [pow_succ']; exact ih

theorem snapshot (r : Bool → ℝ) (t : ℕ) (x : Space I Bool Bool) :
    output r ((drive I)^t) x = r x.2 / Fintype.card (I → Bool) := by
  unfold output
  rw [keep]

theorem transitionRead (J : Type) (x : Space J Bool Bool) (i : J) (t : ℕ) :
    ((drive J ^ t) x).1 i ^^ ((drive J ^ (t+1)) x).1 i = x.2 := by
  rw [pow_succ']
  change ((drive J ^ t) x).1 i ^^ (((drive J ^ t) x).1 i ^^ ((drive J ^ t) x).2) = x.2
  rw [keep]
  cases ((drive J ^ t) x).1 i <;> cases x.2 <;> rfl
end
end DeepThought.ReuseEntropy
