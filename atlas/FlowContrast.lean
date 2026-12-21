import Mathlib
namespace DeepThought.FlowContrast
noncomputable section
open Finset
variable {A : Type} [Fintype A]

/-- A calibrated binary target for a longitudinal increment u with |u| ≤ L. -/
def plus (u L : ℝ) := (1 + (u / L)^3) / 2
def moment (p u : A → ℝ) := ∑ a, p a * (u a)^3
def mass (p u : A → ℝ) (L : ℝ) := ∑ a, p a * plus (u a) L
def echo (q : ℝ) := q^2 + (1-q)^2
def high (q : ℝ) := echo ((q+1)/2)
def low (q : ℝ) := echo (q/2)
def contrast (q : ℝ) := high q - low q

theorem calibrated {u L : ℝ} (hl : 0 < L) (b : |u| ≤ L) :
    0 ≤ plus u L ∧ plus u L ≤ 1 := by
  have h : |u / L| ≤ 1 := by
    rw [abs_div,abs_of_pos hl]; exact (div_le_one hl).mpr b
  have c := pow_le_pow_left₀ (abs_nonneg _) h 3
  rw [← abs_pow,one_pow,abs_le] at c
  unfold plus; constructor <;> linarith

theorem normalized (p u : A → ℝ) (L : ℝ) (hl : 0 < L)
    (hp : ∀ a, 0 ≤ p a) (one : ∑ a, p a = 1) (b : ∀ a, |u a| ≤ L) :
    0 ≤ mass p u L ∧ mass p u L ≤ 1 := by
  unfold mass
  refine ⟨sum_nonneg fun i _ => mul_nonneg (hp i) (calibrated hl (b i)).1,?_⟩
  calc
    _ ≤ ∑ i, p i := sum_le_sum fun i _ => mul_le_of_le_one_right (hp i) (calibrated hl (b i)).2
    _ = 1 := one

/-- For a binary pointer dephasing, sum the weights of ordered pairs
whose branches agree. The scalar q is total positive-branch weight. -/
theorem collision (w : A → ℝ) (f : A → Bool) (one : ∑ a, w a = 1) :
    (∑ i, ∑ j, if f i = f j then w i * w j else 0) =
      echo (∑ i, if f i then w i else 0) := by
  let g (i : A) := if f i then w i else 0
  let h (i : A) := if f i then 0 else w i
  have total : (∑ i, g i) + (∑ i, h i) = 1 := by
    rw [← sum_add_distrib,← one]
    apply sum_congr rfl; intro i _; cases e : f i <;> simp [g,h,e]
  change _ = echo (∑ i, g i)
  unfold echo
  rw [show 1 - (∑ i, g i) = ∑ i, h i by linarith, sq,sq,sum_mul_sum,sum_mul_sum,← sum_add_distrib]
  apply sum_congr rfl; intro i _
  rw [← sum_add_distrib]
  apply sum_congr rfl; intro j _
  cases ei : f i <;> cases ej : f j <;> simp [g,h,ei,ej]

theorem encoded (p u : A → ℝ) (L : ℝ) (one : ∑ a, p a = 1) :
    mass p u L = (1 + moment p u / L^3)/2 := by
  unfold mass moment
  conv_rhs => lhs; lhs; rw [← one]
  rw [sum_div,← sum_add_distrib,sum_div]
  apply sum_congr rfl; intro i _
  unfold plus; rw [div_pow]; ring

theorem blind (p u : A → ℝ) (L : ℝ) (one : ∑ a, p a = 1) :
    echo (mass p (fun a => -u a) L) = echo (mass p u L) := by
  rw [encoded _ _ _ one,encoded _ _ _ one]
  have neg : moment p (fun a => -u a) = -moment p u := by
    unfold moment; rw [← sum_neg_distrib]
    apply sum_congr rfl; intro i _; ring
  rw [neg]; unfold echo; ring

theorem signedMoment (p u : A → ℝ) {L : ℝ} (hl : 0 < L) (one : ∑ a, p a = 1) :
    2 * L^3 * contrast (mass p u L) = moment p u := by
  rw [encoded _ _ _ one]
  unfold contrast high low echo
  field_simp
  <;> ring

theorem fourFifths (p u : A → ℝ) {L : ℝ} (hl : 0 < L) (one : ∑ a, p a = 1)
    (ε r : ℝ) (law : moment p u = -(4/5) * ε * r) :
    contrast (mass p u L) = -(2/5) * ε * r / L^3 := by
  apply (eq_div_iff (by positivity : L^3 ≠ 0)).mpr
  linarith [signedMoment p u hl one]

theorem uncertainty {q a b δ : ℝ}
    (ha : |a - high q| ≤ δ) (hb : |b - low q| ≤ δ) :
    |(a-b) - contrast q| ≤ 2*δ := by
  rw [abs_le] at ha hb ⊢
  unfold contrast
  constructor <;> linarith

/-- Three conditionally independent signs. Positive product means
three positives or one positive in one of three positions. -/
def triple (a : ℝ) := a^3 + 3 * a * (1-a)^2
def linear (u L : ℝ) := (1 + u/L)/2

theorem linearValid {u L : ℝ} (hl : 0 < L) (b : |u| ≤ L) :
    0 ≤ linear u L ∧ linear u L ≤ 1 := by
  have h : |u / L| ≤ 1 := by
    rw [abs_div,abs_of_pos hl]; exact (div_le_one hl).mpr b
  rw [abs_le] at h
  unfold linear; constructor <;> linarith

theorem tripleLinear (u L : ℝ) : triple (linear u L) = plus u L := by
  unfold triple linear plus
  ring

theorem sameIncrement (p u : A → ℝ) {L : ℝ} (hl : 0 < L) (one : ∑ a, p a = 1) :
    2 * L^3 * contrast (∑ i, p i * triple (linear (u i) L)) = moment p u := by
  simp only [tripleLinear]
  exact signedMoment p u hl one

/-- If each of the three signs uses an independent source draw, it is
the marginal sign probability that enters the cubic. -/
theorem freshIncrement (p u : A → ℝ) {L : ℝ} (hl : 0 < L) (one : ∑ a, p a = 1) :
    2 * L^3 * contrast (triple (∑ i, p i * linear (u i) L)) = (∑ i, p i * u i)^3 := by
  have e : (∑ i, p i * linear (u i) L) = linear (∑ i, p i * u i) L := by
    unfold linear
    conv_rhs => lhs; lhs; rw [← one]
    rw [sum_div,← sum_add_distrib,sum_div]
    apply sum_congr rfl; intro i _; ring
  rw [e,tripleLinear]
  unfold contrast high low echo plus
  field_simp
  <;> ring
end
end DeepThought.FlowContrast
