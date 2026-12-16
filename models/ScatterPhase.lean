import ScatterTorus

/-! A projection onto a nonzero pair of means reads its phase
continuously. It still works if only some pairs are monitored and
their squared amplitudes have bounded error. -/
namespace DeepThought.ScatterPhase
open ScatterLine ScatterCube ScatterSplit ScatterPairs ScatterTorus
open ScatterTolerance (μ barrier)
noncomputable section

def room (p : Cube) (J : Set ℕ) (ε : ℕ → ℝ) : Set (State Bool) :=
  {s | s ∈ ScatterLevel.level (seed p) (178/3) ∧
    ∀ n ∈ J, |loadAt s n - (1/4 : ℝ)^n| ≤ ε n}

theorem exact (p : Cube) : room p Set.univ 0 = paired p := by
  ext s
  simp [room, paired, sub_eq_zero]

variable {p : Cube} {J : Set ℕ} {ε : ℕ → ℝ} {n : ℕ}

theorem contains (he : ∀ i, 0 ≤ ε i) : paired p ⊆ room p J ε := by
  intro s h
  exact ⟨h.1, fun i _ => by rw [h.2 i, sub_self, abs_zero]; exact he i⟩

def includeAngles (p : Cube) (J : Set ℕ) (he : ∀ i, 0 ≤ ε i) :
    C(Torus, ↥(room p J ε)) :=
  ⟨fun z => ⟨realise p z, contains he (compatible p z)⟩,
    (continuous_realise p).subtype_mk _⟩

def signal (n : ℕ) (s : State Bool) : ℂ := mode (extract s) n

theorem continuous_signal (n : ℕ) : Continuous (signal n) :=
  (continuous_mode n).comp continuous_extract

theorem protected_mode (hn : n ∈ J) (ht : ε n < barrier p n) (s : ↥(room p J ε)) :
    signal n s.val ≠ 0 := by
  intro h
  have b := s.property.2 n hn
  change mode (extract s.val) n = 0 at h
  rw [offset s.property.1.1, h, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_sub,
    mul_neg, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 2 * (μ p n)^2)] at b
  exact ht.not_ge b

def normal (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨z / (‖z‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z),
      div_self (norm_ne_zero_iff.mpr hz)])⟩

def read (hn : n ∈ J) (ht : ε n < barrier p n) : C(↥(room p J ε), Circle) where
  toFun s := normal (signal n s.val) (protected_mode hn ht s)
  continuous_toFun := by
    have hc : Continuous (fun s : ↥(room p J ε) => signal n s.val) :=
      (continuous_signal n).comp continuous_subtype_val
    refine Continuous.subtype_mk (hc.div (Complex.continuous_ofReal.comp hc.norm) ?_) _
    exact fun s => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (protected_mode hn ht s))

theorem recover_angle (he : ∀ i, 0 ≤ ε i) (hn : n ∈ J) (ht : ε n < barrier p n)
    (z : Torus) : read hn ht (includeAngles p J he z) = z n := by
  apply Circle.ext
  change mode (extract (realise p z)) n / (‖mode (extract (realise p z)) n‖ : ℂ) = _
  rw [realise_mode, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (pos p n), mul_div_cancel_left₀ _ (nonzero p n)]

theorem relative (p : Cube) {r : ℝ} (hr : r < 1/2) (n : ℕ) :
    r * (1/4 : ℝ)^n < barrier p n :=
  (mul_lt_mul_of_pos_right hr (by positivity : 0 < (1/4 : ℝ)^n)).trans_le
    (ScatterTolerance.floor p n)

end
end DeepThought.ScatterPhase
