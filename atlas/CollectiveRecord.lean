import RecordDivergence

namespace DeepThought.CollectiveRecord
open DeepThought.RecordDivergence Real
noncomputable section
variable {V G : Type} [Fintype V] [DecidableEq V] [AddCommGroup G] [Fintype G] [DecidableEq G]

def total (x : V → G) := ∑ i, x i
def pulse (i : V) (h : G) : V → G := fun j => if j = i then h else 0
def write (i : V) (h : G) : Equiv.Perm (V → G) := Equiv.addRight (pulse i h)

omit [Fintype G] [DecidableEq G] in
theorem readout (i : V) (h : G) (x : V → G) :
    total (write i h x) = total x + h := by
  change (∑ j, (x j + pulse i h j)) = _
  simp [Finset.sum_add_distrib,pulse,total]

def flat (_x : V → G) : ℝ := 1 / (Fintype.card (V → G) : ℝ)
def row (h : G) (x : V → G) : ℝ :=
  if total x = h then (Fintype.card G : ℝ) * flat x else 0

theorem transport (i : V) (a b : G) (x : V → G) :
    row b (write i (b-a) x) = row a x := by
  have e : total x + (b-a) = b ↔ total x = a := by
    rw [← eq_sub_iff_add_eq]
    simp
  simp only [row,readout,e,flat]

theorem pooled (x : V → G) :
    ∑ h : G, row h x = (Fintype.card G : ℝ) * flat x := by simp [row]

theorem blind (i : V) (h : G) (A : (V → G) → ℝ)
    (skip : ∀ x y, (∀ j, j ≠ i → x j = y j) → A x = A y) :
    ∑ x, row h x * A x = ∑ x, flat x * A x := by
  have e (b : G) : ∑ x, row b x * A x = ∑ x, row h x * A x := by
    rw [← Equiv.sum_comp (write i (b-h)) (fun x => row b x * A x)]
    apply Finset.sum_congr rfl
    intro x _
    rw [transport,skip (write i (b-h) x) x]
    intro j hj
    change x j + pulse i (b-h) j = x j
    simp [pulse,hj]
  apply mul_left_cancel₀ (show (Fintype.card G : ℝ) ≠ 0 by positivity)
  calc
    _ = ∑ b : G, ∑ x, row b x * A x := by simp_rw [e]; simp
    _ = _ := by
      rw [Finset.sum_comm,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.sum_mul,pooled,mul_assoc]

theorem normalized [Nonempty V] (h : G) :
    ∑ x : V → G, row h x = 1 := by
  have e := blind (Classical.arbitrary V) h (fun _ => 1) (by intros; rfl)
  simpa [flat] using e

theorem cost [Nonempty V] (h : G) :
    KL (row h : (V → G) → ℝ) flat = log (Fintype.card G) := by
  have e (x : V → G) : term (row h x) (flat x) = row h x * log (Fintype.card G) := by
    have p : flat x ≠ 0 := by unfold flat; positivity
    unfold term row
    split
    · rw [mul_div_cancel_right₀ _ p]
    · simp
  unfold KL
  simp_rw [e]
  rw [← Finset.sum_mul,normalized,one_mul]

theorem exactRead (i : V) (h : G) (x : V → G) (hx : row 0 x ≠ 0) :
    total (write i h x) = h := by
  have e : total x = 0 := by by_contra b; simp [row,b] at hx
  rw [readout,e,zero_add]

omit [DecidableEq V] [Fintype G] [DecidableEq G] in
theorem perturb (x y : V → G) : total (x+y) = total x ↔ total y = 0 := by
  simp [total,Finset.sum_add_distrib]

def weight (p : ℝ) (b : Bool) := if b then p else 1-p
def sign (b : Bool) : ℝ := if b then -1 else 1

theorem flipLaw (p : ℝ) :
    (∑ x : V → Bool, (∏ i, weight p (x i)) * ((1 + ∏ i, sign (x i))/2)) =
      (1+(1-2*p)^Fintype.card V)/2 := by
  have a : (∑ x : V → Bool, ∏ i, weight p (x i)) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : V) (b : Bool) => weight p b)]
    simp [weight]
  have b : (∑ x : V → Bool, ∏ i, (weight p (x i)*sign (x i))) =
      (1-2*p)^Fintype.card V := by
    rw [← Fintype.prod_sum (fun (_ : V) (b : Bool) => weight p b * sign b)]
    have t : ∑ i : Bool, weight p i * sign i = 1-2*p := by
      simp [weight,sign]; ring
    simp only [t, Finset.prod_const, Finset.card_univ]
  simp_rw [← mul_div_assoc,mul_add,mul_one,← Finset.prod_mul_distrib]
  rw [← Finset.sum_div,Finset.sum_add_distrib,a,b]

theorem freeCost [Nonempty V] (h : G) (τ : ℝ) :
    free (row h : (V → G) → ℝ) (fun _ => 0) τ - free (flat : (V → G) → ℝ) (fun _ => 0) τ =
      τ * log (Fintype.card G) := by
  have p (x : V → G) : 0 < flat x := by unfold flat; positivity
  have np (x : V → G) : 0 ≤ row h x := by
    unfold row
    split
    · exact mul_nonneg (by positivity) (p x).le
    · exact le_rfl
  have q : ∑ x : V → G, flat x = 1 := by simp [flat]
  rw [gibbs _ _ _ τ (τ * log (1/(Fintype.card (V → G):ℝ))) np p
    (normalized h) q (fun x => by simp [flat]),cost]

def bit (b : Bool) : ZMod 2 := if b then 1 else 0

omit [DecidableEq V] in
theorem parity (x : V → Bool) :
    (1 + ∏ i, sign (x i))/2 = if total (bit ∘ x) = 0 then (1:ℝ) else 0 := by
  have e (s : Finset V) : (∏ i ∈ s, sign (x i)) =
      if (∑ i ∈ s, bit (x i)) = 0 then (1:ℝ) else -1 := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi,Finset.sum_insert hi,ih]
      generalize (∑ j ∈ s, bit (x j)) = z
      have h2 : (1:ZMod 2) + 1 = 0 := by decide
      have hn : (1:ZMod 2) ≠ 0 := by decide
      have hz : z = 0 ∨ z = 1 := by exact (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) z
      rcases hz with rfl|rfl <;> cases x i <;> norm_num [sign,bit,h2,hn]
  rw [e]
  simp only [total,Function.comp_apply]
  split <;> norm_num

theorem survival (p : ℝ) (m : V → ZMod 2) :
    (∑ x : V → Bool, if total (m + bit ∘ x) = total m then ∏ i, weight p (x i) else 0) =
      (1+(1-2*p)^Fintype.card V)/2 := by
  rw [← flipLaw (V := V) p]
  apply Finset.sum_congr rfl
  intro x _
  simp only [parity,perturb]
  split <;> simp

end
end DeepThought.CollectiveRecord
