import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith

namespace DeepThought.RigidBudget

variable {V : Type*} [AddCommGroup V] (T : V → V → V → ℝ)

/-- The three RHS terms telescope to twice the cubic form. -/
theorem two_cubic
    (h1 : ∀ a b c e : V, T (a + b) c e = T a c e + T b c e)
    (h2 : ∀ a b c e : V, T a (b + c) e = T a b e + T a c e)
    (h3 : ∀ a b c e : V, T a b (c + e) = T a b c + T a b e)
    (u v : V) (eq : T v v v = T u u u) :
    2 * T u u u = T (u + v) u u - T v (u + v) u + T v v (u + v) := by
  simp only [h1, h2, h3]
  linarith

/-- Equal cubic values suffice, with no involution hypothesis. -/
theorem cubic_bound
    (h1 : ∀ a b c e : V, T (a + b) c e = T a c e + T b c e)
    (h2 : ∀ a b c e : V, T a (b + c) e = T a b e + T a c e)
    (h3 : ∀ a b c e : V, T a b (c + e) = T a b c + T a b e)
    (u v : V) (eq : T v v v = T u u u) (m y z : ℝ)
    (ha : |T (u + v) u u| ≤ 2 * m * y * z)
    (hb : |T v (u + v) u| ≤ 2 * m * y * z)
    (hc : |T v v (u + v)| ≤ 4 * m * y * z) :
    |T u u u| ≤ 4 * m * y * z := by
  have h := two_cubic T h1 h2 h3 u v eq
  rw [abs_le] at ha hb hc ⊢
  constructor <;> linarith

theorem cubic_bound_sInf {I : Type*} [Nonempty I] (d : I → ℝ) (p y z : ℝ)
    (hy : 0 < y) (hz : 0 < z) (h : ∀ i, |p| ≤ 4 * d i * y * z) :
    |p| ≤ 4 * sInf (Set.range d) * y * z := by
  have pos : 0 < 4*y*z := by positivity
  have hlow : |p| / (4*y*z) ≤ sInf (Set.range d) := by
    apply le_csInf (Set.range_nonempty d)
    rintro _ ⟨i, rfl⟩
    apply (div_le_iff₀ pos).mpr
    linarith [h i]
  linarith [(div_le_iff₀ pos).mp hlow]

end DeepThought.RigidBudget
