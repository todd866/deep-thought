import Mathlib

noncomputable section
namespace DeepThought.HiddenProduct
open Polynomial

section
variable {F : Type*} [Field F] [CharZero F]

-- b is the output heat degree. The two input degrees sum to b+n.
def heat (b n : ℕ) : F[X] :=
  C ((n:F)⁻¹) * X^b * ∑ j ∈ Finset.range n, X^j

theorem divided_difference (b n : ℕ) (hn : 0 < n) :
    (heat b n : F[X]) * (1-X) * C (n:F) = X^b - X^(b+n) := by
  have h : (n:F) ≠ 0 := by exact_mod_cast hn.ne'
  unfold heat
  rw [pow_add]
  calc
    _ = -(C ((n:F)⁻¹) * C (n:F)) * X^b *
        ((∑ j ∈ Finset.range n, X^j) * (X-1)) := by ring
    _ = _ := by rw [geom_sum_mul, ← map_mul, inv_mul_cancel₀ h, map_one]; ring

theorem at_one (b n : ℕ) (hn : 0 < n) :
    (heat b n : F[X]).eval 1 = 1 := by
  have h : (n:F) ≠ 0 := by exact_mod_cast hn.ne'
  simp [heat, eval_finsetSum, h]

-- A tensor coefficient after the calibration denominators are cleared.
-- Each slot contains polarisation, frequency and linear-map factors.
theorem transfer {E T : Type*} [Field E] [Algebra F E] [Fintype T]
    (z : E) (hz : Transcendental F z)
    (b n : T → ℕ) (hn : ∀ i, 0 < n i)
    (slot : T → F[X]) (den : F[X]) (ok : den.eval 1 ≠ 0) (target : F)
    (exactAt : ∑ i, aeval z (slot i) * aeval z (heat (b i) (n i) : F[X]) =
       algebraMap F E target * aeval z den) :
    (∑ i, (slot i).eval 1) / den.eval 1 = target := by
  have poly : (∑ i, slot i * heat (b i) (n i)) = C target * den := by
    apply (transcendental_iff_injective.mp hz)
    simpa only [map_sum, map_mul, aeval_C] using exactAt
  apply (div_eq_iff ok).mpr
  have spec := congrArg (fun f : F[X] => f.eval 1) poly
  simp only [eval_finsetSum, eval_mul, eval_C] at spec
  rw [← spec]
  apply Finset.sum_congr rfl
  intro i _
  rw [at_one (b i) (n i) (hn i), mul_one]

end

-- The band gap excludes heat resonances for every retained term.
theorem nonresonance (L p2 q2 r2 : ℕ) (hL : 0 < L)
    (hp : 36*L^2 ≤ p2) (hq : 36*L^2 ≤ q2) (hr : r2 ≤ 48*L^2) :
    r2 < p2 + q2 := by
  have : 0 < L^2 := by positivity
  omega

def wave (L x : ℤ) (branch sign : Bool) : ℤ :=
  let v := if branch then x+8*L else x-8*L
  if sign then v else -v

-- The first coordinate excludes both self products and conjugate signs.
theorem isolate (L x y w : ℤ) (_hL : 0 < L)
    (hx : L ≤ x ∧ x < 2*L) (hy : L ≤ y ∧ y < 2*L) (hw : L ≤ w ∧ w < 2*L)
    (a b s t : Bool) (hit : wave L x a s + wave L y b t = 2*w) :
    s = true ∧ t = true ∧ a ≠ b ∧ x+y = 2*w := by
  cases a <;> cases b <;> cases s <;> cases t <;> simp [wave] at * <;> omega

-- Unnormalised polarisations, each divided by H in the velocity.
theorem transverse (H x y z : ℝ) :
    (-y)*(x+H)+(H+x)*y = 0 ∧ (-z)*(x-H)+(x-H)*z = 0 ∧
    (-y)*(x-H)+(H+x)*y = 2*H*y ∧ (-z)*(x+H)+(x-H)*z = -2*H*z := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem curl_gain (H x y z : ℝ) (hH : 0 < H) :
    let dx := (2*H*y)*(-z) + (-2*H*z)*(-y)
    let dy := (2*H*y)*0 + (-2*H*z)*(H+x)
    (-((2*x)*dy - (2*y)*dx))/(2*H^2) = 2*x*z*(1+x/H) := by
  dsimp
  field_simp
  ring

theorem gain_bounds (L x z : ℝ) (h : 0 < L)
    (hx : L ≤ x ∧ x < 2*L) (hz : L ≤ z ∧ z < 2*L) :
    1/50 ≤ 2*x*z*(1+x/(8*L))/(10*L)^2 ∧
    2*x*z*(1+x/(8*L))/(10*L)^2 ≤ 1/10 := by
  have hx0 : 0 ≤ x := by linarith
  have hz0 : 0 ≤ z := by linarith
  have h₁ := mul_le_mul hx.1 hz.1 h.le hx0
  have h₂ := mul_le_mul hx.2.le hz.2.le hz0 (by linarith)
  have h₃ : 1+x/(8*L) ≤ 5/4 := by
    have : x/(8*L) ≤ 1/4 := by rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  constructor
  · rw [le_div_iff₀ (by positivity)]
    nlinarith [show 0 ≤ 2*x*z*(x/(8*L)) by positivity]
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 2*x*z)]

-- Any separated scalar product implementation fits into isolated slots.
theorem slots {I A B C : Type*} [Fintype I]
    (gain : I → ℝ) (nz : ∀ i, gain i ≠ 0)
    (f : A → I → ℝ) (g : B → I → ℝ) (decode : C → I → ℝ)
    (target : A → B → C → ℝ)
    (alg : ∀ a b c, (∑ i, decode c i * (f a i * g b i)) = target a b c)
    (a : A) (b : B) (c : C) :
    (∑ i, (decode c i / gain i) * (gain i * (f a i * g b i))) = target a b c := by
  rw [← alg a b c]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_assoc, div_mul_cancel₀ _ (nz i)]

-- For nonzero output frequency the gain has a genuine zero at Z=0.
-- With all calibrations regular there even a single nonzero coefficient
-- is impossible. This is separate from regularity at Z=1.
section
variable {F E T : Type*} [Field F] [Field E] [Algebra F E] [Fintype T]

theorem zero_at_origin (b n : ℕ) (hb : 0 < b) :
    (heat b n : F[X]).eval 0 = 0 := by
  simp [heat, zero_pow hb.ne']

theorem need_calibration (z : E) (hz : Transcendental F z)
    (b n : T → ℕ) (hb : ∀ i, 0 < b i)
    (slot : T → F[X]) (den : F[X]) (ok : den.eval 0 ≠ 0) (target : F)
    (exactAt : ∑ i, aeval z (slot i) * aeval z (heat (b i) (n i) : F[X]) =
       algebraMap F E target * aeval z den) :
    target = 0 := by
  have poly : (∑ i, slot i * heat (b i) (n i)) = C target * den := by
    apply (transcendental_iff_injective.mp hz)
    simpa only [map_sum, map_mul, aeval_C] using exactAt
  have spec := congrArg (fun f : F[X] => f.eval 0) poly
  simp only [eval_finsetSum, eval_mul, eval_C] at spec
  have vanish : (∑ i, (slot i).eval 0 * (heat (b i) (n i) : F[X]).eval 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [zero_at_origin _ _ (hb i), mul_zero]
  exact (mul_eq_zero.mp (spec.symm.trans vanish)).resolve_right ok

end

theorem side_exponent (omega : ℝ) (h : 0 < omega) :
    (3/4 : ℝ) * (3/omega) = 1 ↔ omega = 9/4 := by
  rw [← mul_div_assoc, div_eq_iff h.ne']
  constructor <;> intro h₁ <;> linarith

end DeepThought.HiddenProduct
