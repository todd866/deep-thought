import RecordDivergence
namespace DeepThought.ArrowSupply
open DeepThought.RecordDivergence Finset Real
open scoped Classical
noncomputable section
variable {X : Type} (F J : Equiv.Perm X) (B : X → Bool)
def backwards (n : ℕ) := (F^n).trans J

theorem reflect (step : ∀ x, F (J (F x)) = J x) (n i : ℕ) (hi : i ≤ n) (x : X) :
    F^[i] (backwards F J n x) = J (F^[n-i] x) := by
  change F^[i] (J (F^[n] x)) = _
  induction i generalizing n with
  | zero => simp
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Function.iterate_succ_apply',ih (n := n+1) (by omega),show n+1-i = n-i+1 by omega,
        Function.iterate_succ_apply',step,Nat.succ_sub_succ_eq_sub]

def streak (b : Bool) (n : ℕ) (x : X) := ∀ i ≤ n, B (F^[i] x) = b

theorem flipped (step : ∀ x, F (J (F x)) = J x) (odd : ∀ x, B (J x) = !B x)
    (n : ℕ) (x : X) : streak F B false n (backwards F J n x) ↔ streak F B true n x := by
  constructor
  · intro h i hi
    have e := h (n-i) (by omega)
    rw [reflect F J step _ _ (by omega),odd,Nat.sub_sub_self hi] at e
    simpa using e
  intro h i hi
  rw [reflect F J step _ _ hi,odd,h _ (by omega)]
  rfl

variable [Fintype X] (P : X → ℝ)
def mass (A : X → Prop) := ∑ x, if A x then P x else 0
def run (b : Bool) (n : ℕ) := mass P (streak F B b n)

theorem paired (step : ∀ x, F (J (F x)) = J x) (odd : ∀ x, B (J x) = !B x)
    (n : ℕ) : run F B P false n =
      ∑ x, if streak F B true n x then P (backwards F J n x) else 0 := by
  unfold run mass
  rw [← Equiv.sum_comp (backwards F J n) (fun x => if streak F B false n x then P x else 0)]
  simp only [flipped F J B step odd]

omit [Fintype X] in
theorem stationary (step : ∀ x, F (J (F x)) = J x) (inv : ∀ x, P (F x) = P x)
    (n : ℕ) (x : X) : P (backwards F J n x) = P (J x) := by
  have v (i : ℕ) (y : X) : P (F^[i] y) = P y := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply',inv,ih]
  rw [← v n (backwards F J n x),reflect F J step n n le_rfl,Nat.sub_self]
  rfl

theorem budget (step : ∀ x, F (J (F x)) = J x) (odd : ∀ x, B (J x) = !B x)
    (inv : ∀ x, P (F x) = P x) (K : ℝ) (cap : ∀ x, P x ≤ K * P (J x)) (n : ℕ) :
    run F B P true n ≤ K * run F B P false n := by
  rw [paired F J B P step odd,Finset.mul_sum]
  unfold run mass
  apply sum_le_sum
  intro x _
  by_cases a : streak F B true n x
  · simp only [ite_eq_left a,stationary F J P step inv]
    exact cap x
  simp [a]

/-- Bounds on the two constant histories through observation n+1. -/
def Fresh (p : ℝ) (n : ℕ) :=
  p ≤ run F B P true 0 ∧ run F B P false 0 ≤ 1-p ∧
  ∀ k < n, p * run F B P true k ≤ run F B P true (k+1) ∧
    run F B P false (k+1) ≤ (1-p) * run F B P false k

theorem required (step : ∀ x, F (J (F x)) = J x) (odd : ∀ x, B (J x) = !B x)
    (inv : ∀ x, P (F x) = P x) (K : ℝ) (hK : 0 ≤ K) (cap : ∀ x, P x ≤ K * P (J x))
    (p : ℝ) (hp : 1/2 < p) (hi : p < 1) (n : ℕ) (h : Fresh F B P p n) :
    (p/(1-p))^(n+1) ≤ K := by
  have pos : 0 < 1-p := by linarith
  have bounds (k : ℕ) (hk : k ≤ n) :
      p^(k+1) ≤ run F B P true k ∧ run F B P false k ≤ (1-p)^(k+1) := by
    induction k with
    | zero => simpa using And.intro h.1 h.2.1
    | succ k ih =>
      obtain ⟨a,b⟩ := ih (by omega)
      obtain ⟨u,v⟩ := h.2.2 k hk
      rw [pow_succ' p (k+1),pow_succ' (1-p) (k+1)]
      exact ⟨(mul_le_mul_of_nonneg_left a (by linarith)).trans u,
        v.trans (mul_le_mul_of_nonneg_left b pos.le)⟩
  obtain ⟨a,b⟩ := bounds n le_rfl
  rw [div_pow,div_le_iff₀ (by positivity)]
  exact a.trans ((budget F J B P step odd inv K cap n).trans (mul_le_mul_of_nonneg_left b hK))

theorem impossible (step : ∀ x, F (J (F x)) = J x) (odd : ∀ x, B (J x) = !B x)
    (inv : ∀ x, P (F x) = P x) (full : ∀ x, 0 < P x)
    (p : ℝ) (hp : 1/2 < p) (hi : p < 1) : ¬ ∀ n, Fresh F B P p n := by
  intro h
  let K := ∑ x, P x / P (J x)
  have nn (x : X) (_ : x ∈ univ) := (div_pos (full x) (full (J x))).le
  have cap (x : X) : P x ≤ K * P (J x) :=
    (div_le_iff₀ (full (J x))).mp (single_le_sum nn (mem_univ x))
  have r : 1 < p/(1-p) := (one_lt_div (by linarith)).mpr (by linarith)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt K r
  exact hn.not_ge ((pow_le_pow_right₀ r.le (Nat.le_succ n)).trans
    (required F J B P step odd inv K (sum_nonneg nn) cap p hp hi n (h n)))

section Feedback
variable {Y : Type} (summary : Y → Bool)
/-- A payload, a final adjustable bit and a one-bit register. -/
def relation (s : Y × Bool × Bool) := xor (summary s.1) s.2.1

def exchange (s : Y × Bool × Bool) : Y × Bool × Bool :=
  (s.1, xor (summary s.1) s.2.2, relation summary s)

theorem registered (s : Y × Bool × Bool) :
    (exchange summary s).2.2 = relation summary s := rfl

theorem enforced (s : Y × Bool × Bool) :
    relation summary (exchange summary s) = s.2.2 := by
  unfold relation exchange
  cases summary s.1 <;> cases s.2.2 <;> rfl

theorem reversible : Function.Involutive (exchange summary) := by
  rintro ⟨y,b,r⟩
  simp only [exchange, relation]
  cases summary y <;> cases b <;> cases r <;> rfl

theorem fixedRegisterImpossible (f : Y × Bool → Y × Bool)
    (onto : Function.Surjective f) (y : Y) (target : Bool) :
    ¬ ∀ x, xor (summary (f x).1) (f x).2 = target := by
  intro h
  obtain ⟨x,hx⟩ := onto (y,xor (summary y) (!target))
  specialize h x
  rw [hx] at h
  simp only at h
  cases e : summary y <;> cases target <;> simp [e] at h
end Feedback
end
end DeepThought.ArrowSupply
