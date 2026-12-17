import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace DeepThought.InversionBudget

variable {V : Type*} [AddCommGroup V]

theorem add_zero_slot (g : V → ℝ) (hg : ∀ x y, g (x + y) = g x + g y) : g 0 = 0 := by
  have h := hg 0 0
  rw [add_zero] at h
  linarith

theorem add_neg_slot (g : V → ℝ) (hg : ∀ x y, g (x + y) = g x + g y) (x : V) :
    g (-x) = -g x := by
  have h := hg x (-x)
  rw [add_neg_cancel] at h
  have z := add_zero_slot g hg
  linarith

theorem neg_left (T : V → V → V → ℝ) (h1 : ∀ x y z w, T (x + y) z w = T x z w + T y z w)
    (a c d : V) : T (-a) c d = -T a c d :=
  add_neg_slot (fun x => T x c d) (fun x y => h1 x y c d) a

theorem neg_mid (T : V → V → V → ℝ) (h2 : ∀ x y z w, T x (y + z) w = T x y w + T x z w)
    (a b d : V) : T a (-b) d = -T a b d :=
  add_neg_slot (fun x => T a x d) (fun x y => h2 a x y d) b

theorem neg_right (T : V → V → V → ℝ) (h3 : ∀ x y z w, T x y (z + w) = T x y z + T x y w)
    (a b c : V) : T a b (-c) = -T a b c :=
  add_neg_slot (fun x => T a b x) (fun x y => h3 a b x y) c

theorem inv_expand (T : V → V → V → ℝ) (J : V → V) (p q : V)
    (h1 : ∀ x y z w, T (x + y) z w = T x z w + T y z w)
    (h2 : ∀ x y z w, T x (y + z) w = T x y w + T x z w)
    (h3 : ∀ x y z w, T x y (z + w) = T x y z + T x y w)
    (hJ : ∀ x y z, T (J x) (J y) (J z) = T x y z) (hp : J p = -p) (hq : J q = q) :
    T (p + q) (p + q) (p + q) = T q p p + T p q p + T p p q + T q q q := by
  simp only [h1, h2, h3]
  have m1 := hJ p p p
  have m2 := hJ p q q
  have m3 := hJ q p q
  have m4 := hJ q q p
  rw [hp, neg_left T h1, neg_mid T h2, neg_right T h3] at m1
  rw [hp, hq, neg_left T h1] at m2
  rw [hp, hq, neg_mid T h2] at m3
  rw [hp, hq, neg_right T h3] at m4
  linarith

theorem inv_bound (T : V → V → V → ℝ) (J : V → V) (p q : V) (K : ℝ) (M D : V → ℝ)
    (h1 : ∀ x y z w, T (x + y) z w = T x z w + T y z w)
    (h2 : ∀ x y z w, T x (y + z) w = T x y w + T x z w)
    (h3 : ∀ x y z w, T x y (z + w) = T x y z + T x y w)
    (hJ : ∀ x y z, T (J x) (J y) (J z) = T x y z) (hp : J p = -p) (hq : J q = q)
    (hK : ∀ a b c, |T a b c| ≤ K * M a * D b * D c) :
    |T (p + q) (p + q) (p + q)| ≤
      K * (M q * ((D p) ^ 2 + (D q) ^ 2) + 2 * M p * D p * D q) := by
  rw [inv_expand T J p q h1 h2 h3 hJ hp hq]
  have e1 := abs_add_le (T q p p + T p q p + T p p q) (T q q q)
  have e2 := abs_add_le (T q p p + T p q p) (T p p q)
  have e3 := abs_add_le (T q p p) (T p q p)
  calc
    |T q p p + T p q p + T p p q + T q q q|
        ≤ |T q p p| + |T p q p| + |T p p q| + |T q q q| := by linarith
    _ ≤ K * M q * D p * D p + K * M p * D q * D p + K * M p * D p * D q + K * M q * D q * D q :=
      add_le_add (add_le_add (add_le_add (hK q p p) (hK p q p)) (hK p p q)) (hK q q q)
    _ = K * (M q * ((D p) ^ 2 + (D q) ^ 2) + 2 * M p * D p * D q) := by ring

/-- Combine four estimates from integration by parts. A,B are gradient norms,
a,b Laplacian norms, y,z the corresponding full norms, m the odd velocity norm. -/
theorem combine (x₁ x₂ x₃ x₄ A B a b y z m : ℝ) (hm : 0 ≤ m)
    (hb : 0 ≤ B*b) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hY : A^2+B^2=y^2) (hZ : a^2+b^2=z^2)
    (h₁ : |x₁| ≤ m*A*a) (h₂ : |x₂| ≤ m*A*a)
    (h₃ : |x₃| ≤ 2*m*A*a) (h₄ : |x₄| ≤ m*B*b) :
    |x₁+x₂+x₃+x₄| ≤ 4*m*y*z := by
  have hc : A*a+B*b ≤ y*z := by
    have hi : (A*a+B*b)^2 + (A*b-B*a)^2 = (y*z)^2 := by
      rw [mul_pow, ← hY, ← hZ]
      ring
    nlinarith [sq_nonneg (A*b-B*a), mul_nonneg hy hz]
  linarith [abs_add_le x₁ x₂, abs_add_le (x₁+x₂) x₃, abs_add_le (x₁+x₂+x₃) x₄,
    mul_le_mul_of_nonneg_left hc hm, mul_nonneg hm hb]

theorem log_growth (p y z m v : ℝ) (hy : 0 < y) (hv : 0 < v)
    (hp : |p| ≤ 4*m*y*z) :
    2*(-p-v*z^2)/y^2 ≤ 8*m^2/v := by
  rw [div_le_div_iff₀ (by positivity) hv]
  linarith [mul_le_mul_of_nonneg_right ((neg_le_abs p).trans hp) hv.le,
    sq_nonneg (v*z-2*m*y)]

theorem integrated (L C cost v growth : ℝ) (hv : 0 < v)
    (rate : L/2 - C ≤ growth) (upper : growth ≤ 8*cost/v) :
    v/16*L - v*C/8 ≤ cost := by
  linarith [(le_div_iff₀ hv).mp (rate.trans upper)]

end DeepThought.InversionBudget
