import RecallSampling
noncomputable section
namespace DeepThought.RecallNoise
open Real Finset RecallSampling

variable {r : ℕ}

def freq (a : ℝ) (i : Fin r) := ((i.val:ℝ)+1)*a

/-- Modes outside the varied block add the same arbitrary background. -/
def signal (a d : ℝ) (bg : ℝ → ℝ) (c : Fin r → ℝ) (t : ℝ) :=
  bg t + sample (freq a) d c t

def masks (r : ℕ) (a d ε : ℝ) (bg : ℝ → ℝ) :=
  ∃ y : ℝ → ℝ, ∀ c : Fin r → ℝ, (∀ i, |c i| ≤ 3) →
    ∀ t : ℝ, |y t - signal a d bg c t| ≤ ε

theorem sums (n : ℕ) :
    (∑ i : Fin n, ((i.val:ℝ)+1)) = n*((n:ℝ)+1)/2 ∧
    (∑ i : Fin n, ((i.val:ℝ)+1)^2) = n*((n:ℝ)+1)*(2*(n:ℝ)+1)/6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Fin.sum_univ_castSucc,Fin.val_castSucc,Fin.val_last,ih.1,ih.2,Nat.cast_succ]
    constructor <;> ring

theorem delta (a d : ℝ) (bg : ℝ → ℝ) (b c : Fin r → ℝ) (t : ℝ) :
    signal a d bg b t - signal a d bg c t =
    ∑ i, (c i - b i)*freq a i*sin (freq a i*t)/30 := by
  unfold signal sample
  rw [add_sub_add_left_eq_sub,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  simp [vel,PulseRecall.terminal,PulseRecall.x,PulseRecall.v]
  ring

theorem sufficient {a ε : ℝ} (ha : 0 < a) (d : ℝ) (bg : ℝ → ℝ)
    (h : a*r*((r:ℝ)+1)/20 ≤ ε) : masks r a d ε bg := by
  refine ⟨signal a d bg (0 : Fin r → ℝ),?_⟩
  intro c hc t
  rw [delta]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i : Fin r, a/10*((i.val:ℝ)+1) := by
      apply sum_le_sum
      intro i _
      have hp : 0 < freq a i := by unfold freq; positivity
      simp only [Pi.zero_apply,sub_zero,abs_div,abs_mul,abs_of_pos hp,abs_of_pos (by norm_num : (0:ℝ)<30)]
      have e := mul_le_mul (mul_le_mul_of_nonneg_right (hc i) hp.le)
        (abs_sin_le_one (freq a i*t)) (abs_nonneg _) (by positivity)
      unfold freq at *
      linarith
    _ = a*r*((r:ℝ)+1)/20 := by rw [← mul_sum,(sums r).1]; ring
    _ ≤ ε := h

theorem necessary {a ε d : ℝ} {bg : ℝ → ℝ} (ha : 0 < a) (hr : 0 < r)
    (h : masks r a d ε bg) : a*((r:ℝ)+1)*(2*(r:ℝ)+1)/60 ≤ ε := by
  obtain ⟨y,hy⟩ := h
  let t := π / (2*r*a)
  have hp : (0:ℝ) < r := by exact_mod_cast hr
  have l := (abs_le.mp (hy (fun _ => -3) (by intro i; norm_num) t)).1
  have u := (abs_le.mp (hy (fun _ => 3) (by intro i; norm_num) t)).2
  have gap : signal a d bg (fun _ : Fin r => -3) t -
      signal a d bg (fun _ : Fin r => 3) t ≤ 2*ε := by linarith
  rw [delta] at gap
  have target : a*((r:ℝ)+1)*(2*(r:ℝ)+1)/30 ≤ 2*ε := by
    refine le_trans ?_ gap
    calc
      _ = ∑ i : Fin r, a/(5*r)*((i.val:ℝ)+1)^2 := by
        rw [← mul_sum,(sums r).2]
        field_simp
        ring
      _ ≤ _ := by
        apply sum_le_sum
        intro i _
        have hi : (i.val:ℝ)+1 ≤ r := by exact_mod_cast i.isLt
        have z : freq a i * t = ((i.val:ℝ)+1)*π/(2*r) := by
          unfold freq t
          field_simp
        rw [z]
        have bound : ((i.val:ℝ)+1)*π/(2*r) ≤ π/2 := by
          apply (div_le_iff₀ (by positivity : (0:ℝ)<2*r)).mpr
          nlinarith [Real.pi_pos]
        have s := mul_le_sin (by positivity) bound
        have eq : 2/π * (((i.val:ℝ)+1)*π/(2*r)) = ((i.val:ℝ)+1)/r := by field_simp
        rw [eq] at s
        unfold freq
        convert mul_le_mul_of_nonneg_left s
          (show 0 ≤ ((i.val:ℝ)+1)*a/5 by positivity) using 1 <;> ring
  linarith

theorem single {a ε : ℝ} (ha : 0 < a) (d : ℝ) (bg : ℝ → ℝ) :
    masks 1 a d ε bg ↔ a/10 ≤ ε := by
  constructor
  · intro h
    have e := necessary ha (by decide : 0 < 1) h
    norm_num at e
    linarith
  · intro h
    apply sufficient ha
    norm_num
    linarith

/-- The first four full ranges fit a common trace. No larger prefix does. -/
theorem four (d : ℝ) (bg : ℝ → ℝ) :
    masks 4 (π/3142) d (1/1000) bg ∧
    ∀ j : ℕ, 5 ≤ j → ¬ masks j (π/3142) d (1/1000) bg := by
  constructor
  · apply sufficient (by positivity)
    norm_num
    linarith [Real.pi_lt_d4]
  · intro j hj h
    have e := necessary (by positivity : 0 < π/3142) (by omega : 0 < j) h
    have b : (5:ℝ) ≤ j := by exact_mod_cast hj
    have p : (3:ℝ)/3142 * 6 * 11 ≤ π/3142*((j:ℝ)+1)*(2*(j:ℝ)+1) := by
      have hπ := Real.pi_gt_three
      gcongr <;> linarith
    linarith

/-- A single grid size works for all drifts and all unchanged backgrounds. -/
theorem unbounded (r : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ n : ℕ, r ≤ n ∧ ∀ d bg, masks r (π/((n:ℝ)+1)) d ε bg := by
  obtain ⟨m,hm⟩ := exists_nat_gt (π*r*((r:ℝ)+1)/(20*ε))
  refine ⟨m+r, by omega, fun d bg => sufficient (by positivity) d bg ?_⟩
  rw [div_lt_iff₀ (by positivity : (0:ℝ)<20*ε)] at hm
  push_cast
  field_simp
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) r) he.le]

end DeepThought.RecallNoise
