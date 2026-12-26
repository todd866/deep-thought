import PhaseHistory
namespace DeepThought.ClockDetection
open NetworkClosure PhaseHistory Finset
noncomputable section
abbrev Triple := Bool × Bool × Bool
def parity (x : Triple) := spin x.1 * spin x.2.1 * spin x.2.2
def weight (m : ℚ) (x : Triple) := 1 + m * parity x
def likelihood (n : ℕ) (m : ℚ) (x : Fin n → Triple) := ∏ i, weight m (x i)

theorem link (a b c u : ℚ) (i j : ℕ) (x : Fin 3 → Bool) :
    readout a b c u i j x =
    weight (u^3 * signal (a*b) (a*c) i j) (x 0,x 1,x 2) := by
  rw [gaps]; rfl

theorem first (m : ℚ) : ∑ x, weight m x = 8 := by
  simp [Fintype.sum_prod_type, weight, parity, spin]
  ring

theorem second (m : ℚ) : ∑ x, (weight m x)^2 = 8 * (1 + m^2) := by
  simp [Fintype.sum_prod_type, weight, parity, spin]
  ring

theorem total (n : ℕ) (m : ℚ) : ∑ x, likelihood n m x = 8^n := by
  unfold likelihood
  rw [← Fintype.prod_sum (fun (_ : Fin n) (x : Triple) => weight m x)]
  simp [first]

theorem square (n : ℕ) (m : ℚ) :
    ∑ x, (likelihood n m x)^2 = (8:ℚ)^n * (1+m^2)^n := by
  unfold likelihood
  simp_rw [← prod_pow]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (x : Triple) => (weight m x)^2)]
  simp [second,mul_pow]

theorem count (n : ℕ) : (∑ _x : Fin n → Triple, (1:ℚ)) = 8^n := by
  simp [Triple]

theorem variance (n : ℕ) (m : ℚ) :
    ∑ x, (likelihood n m x - 1)^2 = (8:ℚ)^n * ((1+m^2)^n - 1) := by
  simp_rw [sub_sq, one_pow, mul_one]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, total, square, count]
  ring

variable {n : ℕ}
-- d is the conditional probability of calling the clock live.
def success (m : ℚ) (d : (Fin n → Triple) → ℚ) :=
  (∑ x, (likelihood n m x * d x + (1 - d x))) / (2 * 8^n)

theorem advantage (m : ℚ) (d : (Fin n → Triple) → ℚ) :
    (4 * success m d - 2) * 8^n =
    ∑ x, (likelihood n m x - 1) * (2 * d x - 1) := by
  have h : ∀ x, (likelihood n m x - 1) * (2 * d x - 1) =
      2 * (likelihood n m x * d x + (1 - d x)) - likelihood n m x - 1 :=
    fun x => by ring
  simp_rw [h]
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, total, count]
  unfold success
  field_simp
  ring

theorem detection (m : ℚ) (d : (Fin n → Triple) → ℚ)
    (hd : ∀ x, d x ∈ Set.Icc (0:ℚ) 1) :
    (4 * success m d - 2)^2 ≤ (1+m^2)^n - 1 := by
  have h : ∑ x, (2*d x - 1)^2 ≤ (8:ℚ)^n := by
    rw [← count]
    apply sum_le_sum
    intro x _
    nlinarith [mul_nonneg (hd x).1 (sub_nonneg.mpr (hd x).2)]
  apply le_of_mul_le_mul_right _ (show 0 < ((8:ℚ)^n)^2 by positivity)
  rw [← mul_pow,advantage]
  refine (sum_mul_sq_le_sq_mul_sq univ (fun x => likelihood n m x - 1)
    (fun x => 2*d x - 1)).trans ?_
  refine (mul_le_mul_of_nonneg_left h (sum_nonneg fun x _ => sq_nonneg _)).trans ?_
  rw [variance]
  exact le_of_eq (by ring)

theorem threshold (m : ℚ) (d : (Fin n → Triple) → ℚ)
    (hd : ∀ x, d x ∈ Set.Icc (0:ℚ) 1) (win : 3/4 ≤ success m d) :
    2 ≤ (1+m^2)^n := by
  have h : 1 ≤ 4 * success m d - 2 := by linarith
  nlinarith [detection m d hd]

def choose (m : ℚ) (x : Fin n → Triple) : ℚ :=
  if 1 ≤ likelihood n m x then 1 else 0

theorem valid (m : ℚ) (x : Fin n → Triple) : choose m x ∈ Set.Icc (0:ℚ) 1 := by
  unfold choose
  split <;> simp

theorem optimal (m : ℚ) (d : (Fin n → Triple) → ℚ)
    (hd : ∀ x, d x ∈ Set.Icc (0:ℚ) 1) :
    success m d ≤ success m (@choose n m) := by
  unfold success
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro x _
  unfold choose
  split
  · rename_i h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hd x).2)]
  · rename_i h
    nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (hd x).1]

theorem compression (m : ℚ) (x y : Fin n → Triple)
    (h : ∀ i, parity (x i) = parity (y i)) : choose m x = choose m y := by
  have e : likelihood n m x = likelihood n m y := by
    unfold likelihood
    apply prod_congr rfl
    intro i _
    rw [weight,weight,h]
  simp only [choose,e]

theorem growth (n : ℕ) (x : ℚ) (hx : 0 ≤ x) :
    (1 - n*x) * (1+x)^n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [pow_succ]
    calc
      _ = (1 - n*x) * (1+x)^n - (n+1)*x^2*(1+x)^n := by ring
      _ ≤ _ := (sub_le_self _ (by positivity)).trans ih

theorem sample_budget (m : ℚ) (d : (Fin n → Triple) → ℚ)
    (hd : ∀ x, d x ∈ Set.Icc (0:ℚ) 1) (win : 3/4 ≤ success m d) :
    1/2 ≤ n*m^2 := by
  by_contra! h
  have ht := threshold m d hd win
  have hg := growth n (m^2) (sq_nonneg m)
  nlinarith [mul_nonneg (show 0 ≤ 1 - n*m^2 by linarith) (sub_nonneg.mpr ht)]

end
end DeepThought.ClockDetection
