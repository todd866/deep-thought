import Mathlib

noncomputable section
namespace DeepThought.HiddenStress

-- Coefficients after averaging the periodic shear in HIDDEN_STRESS.md.
-- The PDE reduction and existence argument are given on paper.
def derivative (j c : ℝ) := -(j / 4) - j * c / 2
def rate (j c : ℝ) := (1/j) * derivative j c / 2

theorem spectrum_rate (j c : ℝ) (hj : 0 < j) :
    rate j c = -1/8 - c/4 := by
  unfold rate derivative
  field_simp
  ring

theorem phase_endpoints (j : ℝ) (hj : 0 < j) :
    rate j (-1) = 1/8 ∧ rate j 1 = -3/8 := by
  rw [spectrum_rate j _ hj, spectrum_rate j _ hj]
  norm_num

-- Both quadratures of the velocity derivative recover the phase pair.
def quadratures (j : ℝ) (p : ℝ × ℝ) :=
  (derivative j p.1, j * p.2 / 2)

theorem phase_readable (j : ℝ) (hj : 0 < j) : Function.Injective (quadratures j) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  simp only [quadratures, derivative, Prod.mk.injEq] at h ⊢
  constructor
  · apply mul_left_cancel₀ hj.ne'
    linarith [h.1]
  · apply mul_left_cancel₀ hj.ne'
    linarith [h.2]

def rates {m : ℕ} (s : Fin m → Bool) (i : Fin m) :=
  rate ((i.val:ℝ) + 1) (if s i then -1 else 1)

theorem all_distinct (m : ℕ) : Function.Injective (@rates m) := by
  intro s t he
  funext i
  have eq := congrFun he i
  unfold rates at eq
  rw [spectrum_rate _ _ (by positivity), spectrum_rate _ _ (by positivity)] at eq
  split_ifs at eq <;> simp_all <;> norm_num at eq

theorem record_size {m : ℕ} {A : Type} [Fintype A]
    (record : (Fin m → Bool) → A) (decode : A → Fin m → ℝ)
    (exact_readout : ∀ s, decode (record s) = rates s) :
    2^m ≤ Fintype.card A := by
  have inj : Function.Injective record := by
    intro s t he
    apply all_distinct m
    rw [← exact_readout, ← exact_readout, he]
  simpa using Fintype.card_le_of_injective record inj

theorem worst_error (estimate : ℝ) :
    1/4 ≤ |estimate - 1/8| ∨ 1/4 ≤ |estimate - (-3/8)| := by
  by_cases h : estimate ≤ -1/8
  · left
    linarith [neg_le_abs (estimate - 1/8)]
  · right
    linarith [le_abs_self (estimate - (-3/8))]

end DeepThought.HiddenStress
