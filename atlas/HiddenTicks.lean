import Mathlib
namespace DeepThought.HiddenTicks
open Real
noncomputable section

variable {S E : Type*} [Fintype E]
def rate (L : E → S → ℝ) (i j : S) := ∑ e, (L e i - L e j)^2

theorem zero_rate (L : E → S → ℝ) (i j : S) :
    rate L i j = 0 ↔ ∀ e, L e i = L e j := by
  unfold rate
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp [sub_eq_zero]

/-- Twice a coherence for a balanced pair, real and imaginary parts. -/
def wave (g ω t : ℝ) : ℂ :=
  ↑(exp (-g*t)*cos (ω*t)) - ↑(exp (-g*t)*sin (ω*t))*Complex.I

theorem wave_deriv (g ω t : ℝ) :
    HasDerivAt (wave g ω) ((-(g : ℂ) - Complex.I*ω)*wave g ω t) t := by
  have e := ((hasDerivAt_id' t).const_mul (-g)).exp
  have a := (hasDerivAt_id' t).const_mul ω
  have d := (e.mul a.cos).ofReal_comp.sub ((e.mul a.sin).ofReal_comp.mul_const Complex.I)
  unfold wave
  convert d using 1
  simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_one]
  ring_nf
  rw [Complex.I_sq]
  ring

def generator (L : E → S → ℝ) (H : S → ℝ) (i j : S) : ℂ :=
  -(rate L i j : ℂ) - Complex.I*↑(H i-H j)

def evolve (L : E → S → ℝ) (H : S → ℝ) (ρ : S → S → ℂ) (t : ℝ) (i j : S) :=
  ρ i j * wave (rate L i j) (H i-H j) t

theorem equation (L : E → S → ℝ) (H : S → ℝ) (ρ : S → S → ℂ) (t : ℝ) (i j : S) :
    HasDerivAt (fun s => evolve L H ρ s i j) (generator L H i j * evolve L H ρ t i j) t := by
  unfold evolve generator
  convert (wave_deriv (rate L i j) (H i-H j) t).const_mul (ρ i j) using 1
  ring

theorem initial (L : E → S → ℝ) (H : S → ℝ) (ρ : S → S → ℂ) (i j : S) :
    evolve L H ρ 0 i j = ρ i j := by simp [evolve, wave]

theorem fixed_entry (L : E → S → ℝ) (H : S → ℝ) (ρ : S → S → ℂ) (t : ℝ) (i j : S)
    (h : i = j ∨ ρ i j = 0) : evolve L H ρ t i j = ρ i j := by
  rcases h with rfl|h <;> simp_all [evolve, rate, wave]

theorem sample (g ω : ℝ) (ho : ω ≠ 0) (n : ℕ) :
    (wave g ω (n*π/ω)).re = exp (-g*(n*π/ω)) * (-1)^n := by
  have h : ω*(n*π/ω) = n*π := by field_simp
  simp only [wave, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, h, Real.cos_nat_mul_pi]

theorem visible (g ω : ℝ) (ho : ω ≠ 0) (n : ℕ) (δ : ℝ) (hd : 0 < δ) :
    δ ≤ |(wave g ω (n*π/ω)).re| ↔ g*(n*π/ω) ≤ -log δ := by
  rw [sample g ω ho n, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
    abs_of_pos (exp_pos _), ← Real.log_le_log_iff hd (exp_pos _), Real.log_exp, neg_mul]
  constructor <;> intro h <;> linarith

theorem perpetual (L : E → S → ℝ) (i j : S) (ω : ℝ) (ho : 0 < ω) :
    (∀ n : ℕ, (wave (rate L i j) ω (n*π/ω)).re = (-1)^n) ↔
      ∀ e, L e i = L e j := by
  rw [← zero_rate]
  constructor
  · intro h
    have a := h 1
    rw [sample _ _ ho.ne'] at a
    simp only [pow_one, Nat.cast_one, one_mul, mul_neg, mul_one, neg_inj, Real.exp_eq_one_iff,
      mul_eq_zero, neg_eq_zero] at a
    exact a.resolve_right (by positivity)
  · intro h n
    rw [sample _ _ ho.ne', h]
    simp

variable [DecidableEq S]
def pair (i j x y : S) : ℂ :=
  if (x = i ∨ x = j) ∧ (y = i ∨ y = j) then 1/2 else 0

/-- Omitting a distinguishing coordinate leaves only static entries in the partial trace. -/
theorem invisible {B : Type*} (tag : S → B) (i j : S) (sep : tag i ≠ tag j)
    (L : E → S → ℝ) (H : S → ℝ) (t : ℝ) (x y : S) (same : tag x = tag y) :
    evolve L H (pair i j) t x y = pair i j x y := by
  apply fixed_entry
  by_cases h : (x = i ∨ x = j) ∧ (y = i ∨ y = j)
  · rcases h with ⟨rfl|rfl,rfl|rfl⟩ <;> simp_all
  · right; simp [pair, h]

theorem local_expectation [Fintype S] {B : Type*} (tag : S → B) (i j : S)
    (sep : tag i ≠ tag j) (L : E → S → ℝ) (H : S → ℝ) (t : ℝ)
    (A : S → S → ℂ) (locality : ∀ x y, tag x ≠ tag y → A y x = 0) :
    (∑ x, ∑ y, evolve L H (pair i j) t x y * A y x) =
      ∑ x, ∑ y, pair i j x y * A y x := by
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases h : tag x = tag y
  · rw [invisible tag i j sep L H t x y h]
  · rw [locality x y h, mul_zero, mul_zero]

def joint (i j : S) (ρ : S → S → ℂ) := 2*(ρ i j).re

theorem signal (L : E → S → ℝ) (H : S → ℝ) (i j : S) (t : ℝ) :
    joint i j (evolve L H (pair i j) t) = (wave (rate L i j) (H i-H j) t).re := by
  unfold joint evolve
  rw [show pair i j i j = 1/2 by simp [pair], Complex.mul_re]
  norm_num
  ring

omit [DecidableEq S] in
theorem aligned_gap (L : E → S → ℝ) (H : S → ℝ) (c : E → ℝ) (i j : S)
    (align : H i-H j = ∑ e, c e*(L e i-L e j)) :
    (H i-H j)^2 ≤ (∑ e, c e^2)*rate L i j := by
  rw [align]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c (fun e => L e i-L e j)

theorem aligned_time (L : E → S → ℝ) (H : S → ℝ) (c : E → ℝ) (i j : S)
    (align : H i-H j = ∑ e, c e*(L e i-L e j))
    (ho : 0 < H i-H j) (δ : ℝ) (hd : 0 < δ) (n : ℕ) (T : ℝ)
    (whenRead : T = n*π/(H i-H j))
    (readable : δ ≤ |joint i j (evolve L H (pair i j) T)|) :
    (n*π)^2 ≤ (∑ e, c e^2)*(-log δ)*T := by
  rw [signal, whenRead, visible _ _ ho.ne' _ _ hd, ← whenRead] at readable
  have ht : 0 ≤ T := by rw [whenRead]; positivity
  have a := mul_le_mul_of_nonneg_right (aligned_gap L H c i j align) (sq_nonneg T)
  have b := mul_le_mul_of_nonneg_left readable
    (show 0 ≤ (∑ e, c e^2)*T from mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) ht)
  have e : n*π = (H i-H j)*T := by rw [whenRead]; field_simp
  rw [e, mul_pow]
  linarith only [a,b]

def noise (a b : ℝ) (_ : Unit) (x : Bool × Bool) :=
  (if x.1 then a else 0) + (if x.2 then b else 0)

theorem mismatch (a b : ℝ) :
    rate (noise a b) (true,false) (false,true) = (a-b)^2 := by
  simp [rate, noise]

theorem half_periods (a b : ℝ) (n : ℕ) (δ : ℝ) (hd : 0 < δ) :
    δ ≤ |(wave (rate (noise a b) (true,false) (false,true)) 1 (n*π)).re| ↔
      (a-b)^2*(n*π) ≤ -log δ := by
  rw [mismatch]
  simpa using visible ((a-b)^2) 1 one_ne_zero n δ hd

/- A persistent pair exists exactly when energy distinguishes two words
that all noise channels identify. -/
omit [DecidableEq S] in
theorem existence (L : E → S → ℝ) (H : S → ℝ) :
    (∃ i j, H j < H i ∧ ∀ n : ℕ,
      (wave (rate L i j) (H i-H j) (n*π/(H i-H j))).re = (-1)^n) ↔
    ¬ (∀ i j, (∀ e, L e i = L e j) → H i = H j) := by
  constructor
  · rintro ⟨i,j,h,p⟩ f
    exact h.ne' (f i j ((perpetual L i j _ (sub_pos.mpr h)).mp p))
  · intro h
    push Not at h
    obtain ⟨i,j,p,d⟩ := h
    rcases d.lt_or_gt with u|u
    · exact ⟨j,i,u,(perpetual L j i _ (sub_pos.mpr u)).mpr (fun e => (p e).symm)⟩
    exact ⟨i,j,u,(perpetual L i j _ (sub_pos.mpr u)).mpr p⟩

open Filter Topology

theorem amplitude (g ω t : ℝ) : ‖wave g ω t‖ = exp (-g*t) := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (exp_pos _).le, Complex.sq_norm, Complex.normSq_apply]
  simp only [wave, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  linear_combination exp (-g*t)^2 * Real.sin_sq_add_cos_sq (ω*t)

theorem fades (g ω : ℝ) (hg : 0 < g) : Tendsto (wave g ω) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [amplitude, neg_mul]
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hg)

def retained (L : E → S → ℝ) (ρ : S → S → ℂ) (i j : S) :=
  if rate L i j = 0 then ρ i j else 0

omit [DecidableEq S] in
theorem entry_limit (L : E → S → ℝ) (H : S → ℝ)
    (same : ∀ i j, (∀ e, L e i = L e j) → H i = H j) (ρ : S → S → ℂ) (i j : S) :
    Tendsto (fun t => evolve L H ρ t i j) atTop (𝓝 (retained L ρ i j)) := by
  by_cases h : rate L i j = 0
  · simp only [evolve, retained, h, same i j ((zero_rate L i j).mp h), sub_self]
    simp [wave]
  · have pos : 0 < rate L i j :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm h)
    simpa only [evolve, retained, h, ↓reduceIte, mul_zero] using
      (fades _ (H i-H j) pos).const_mul (ρ i j)

omit [DecidableEq S] in
theorem all_readings [Fintype S] (L : E → S → ℝ) (H : S → ℝ)
    (same : ∀ i j, (∀ e, L e i = L e j) → H i = H j) (ρ A : S → S → ℂ) :
    Tendsto (fun t => ∑ i, ∑ j, evolve L H ρ t i j * A j i) atTop
      (𝓝 (∑ i, ∑ j, retained L ρ i j * A j i)) := by
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  exact fun j _ => (entry_limit L H same ρ i j).mul_const (A j i)

end
end DeepThought.HiddenTicks
