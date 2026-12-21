import RankBias
namespace DeepThought.BiasNoise
open DeepThought.PulseRank DeepThought.RankNoise DeepThought.RankBias Real
noncomputable section

def Near (s u : ℕ → ℝ) (η : ℝ) :=
  |s 1-u 1| < η ∧ |s 5-u 5| < η ∧ |s 9-u 9| < η

theorem budget {a b c η : ℝ} (ha : |a| < η) (hb : |b| < η) (hc : |c| < η) :
    |a-c| + |(a-b)+(c-b)| < 4*η := by
  rw [abs_lt] at ha hb hc
  rcases le_total 0 (a-c) with h|h
  · rw [abs_of_nonneg h, ← lt_sub_iff_add_lt', abs_lt]
    constructor <;> linarith
  rw [abs_of_nonpos h]
  rw [← lt_sub_iff_add_lt', abs_lt]
  constructor <;> linarith

theorem amplify {s u : ℕ → ℝ} {η : ℝ} (h : Near s u η) (i : ℕ) :
    |contrast s i - contrast u i| < 4*η := by
  let a := s 1-u 1
  let b := s 5-u 5
  let c := s 9-u 9
  let x := (i+1:ℝ)*(π/12)
  have g : |cos x / √3| ≤ 1 := by
    rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < √3),div_le_iff₀ (by positivity)]
    nlinarith [abs_cos_le_one x,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),
      Real.sqrt_nonneg (3:ℝ)]
  have e : contrast s i - contrast u i =
      (a-c)*(cos x/√3) - ((a-b)+(c-b))*sin x := by
    unfold contrast a b c x
    ring
  rw [e]
  apply lt_of_le_of_lt (abs_sub _ _)
  rw [abs_mul,abs_mul]
  exact lt_of_le_of_lt (add_le_add (mul_le_of_le_one_right (abs_nonneg _) g)
    (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one x))) (budget h.1 h.2.1 h.2.2)

def Possible3 (j : Fin 12) (d G η : ℝ) (s : ℕ → ℝ) :=
  ∃ t g b, G ≤ g ∧ |t-centre j.val| ≤ π/24-d ∧ Near s (bank t g b) η

theorem recover3 {j : Fin 12} {d G η : ℝ} {s : ℕ → ℝ}
    (hd : 0 ≤ d) (hG : 0 < G) (he : η ≤ G*sin d/4)
    (h : Possible3 j d G η s) : rank (contrast s) = j.val := by
  obtain ⟨t,g,b,hg,ht,hs⟩ := h
  have gp := hG.trans_le hg
  have pos := sin_nonneg_of_nonneg_of_le_pi hd (by linarith [abs_nonneg (t-centre j.val),pi_pos])
  have test (i : ℕ) (hi : i < 11) : 0 < contrast s i ↔ i < j.val := by
    have z := amplify hs i
    rw [reconstruct] at z
    rw [← div_pos_iff_of_pos_right gp]
    apply signGuard hd _ _ j.isLt hi ht
    rw [div_sub' gp.ne', abs_div, abs_of_pos gp, div_lt_iff₀ gp]
    linarith [mul_le_mul_of_nonneg_right hg pos]
  have e : (Finset.range 11).filter (fun i => 0 < contrast s i) = Finset.range j.val := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range]
    exact ⟨fun h => (test i h.1).mp h.2,fun h => ⟨by omega,(test i (by omega)).mpr h⟩⟩
  rw [rank,e,Finset.card_range]

def middle (G d : ℝ) (i : ℕ) := G*cos d*cos ((i+1:ℝ)*(π/12))

theorem sharedSample {G d η : ℝ} (h : |G*sin d| < 4*η) :
    Near (middle G d) (bank (π/2+d) G (-3*G*sin d/4)) η := by
  have one (i : ℕ) (v : sin ((i+1:ℝ)*(π/12)) = 1/2 ∨ sin ((i+1:ℝ)*(π/12)) = 1) :
      |middle G d i - bank (π/2+d) G (-3*G*sin d/4) i| < η := by
    unfold middle bank signal
    rw [sin_sub,sin_add,cos_add,sin_pi_div_two,cos_pi_div_two,abs_lt]
    rw [abs_lt] at h
    rcases v with v|v <;> rw [v] <;> constructor <;> linarith
  refine ⟨one 1 (Or.inl ?_),one 5 (Or.inr ?_),one 9 (Or.inl ?_)⟩
  · convert sin_pi_div_six using 2
    norm_num
    ring
  · convert sin_pi_div_two using 2
    norm_num
    ring
  · rw [show ((9:ℕ)+1:ℝ)*(π/12) = π-π/6 by norm_num; ring, sin_pi_sub,sin_pi_div_six]

theorem sharp3 {G d η : ℝ} (hG : 0 < G) (hd : 0 ≤ d) (hu : d ≤ π/24) :
    (∃ D : (ℕ → ℝ) → ℕ, ∀ j s, Possible3 j d G η s → D s = j.val) ↔ η ≤ G*sin d/4 := by
  constructor
  · rintro ⟨D,h⟩
    by_contra! e
    have p := mul_nonneg hG.le (sin_nonneg_of_nonneg_of_le_pi hd (by linarith [pi_pos]))
    have a : Possible3 5 d G η (middle G d) := by
      refine ⟨π/2+(-d),G,-3*G*sin (-d)/4,le_rfl,?_,?_⟩
      · rw [abs_le]; norm_num [centre]; constructor <;> linarith
      · have z := sharedSample (G := G) (d := -d) (η := η) (by rw [sin_neg,mul_neg,abs_neg,abs_of_nonneg p]; linarith)
        rw [show middle G (-d) = middle G d by funext i; simp [middle]] at z
        exact z
    have b : Possible3 6 d G η (middle G d) := by
      refine ⟨π/2+d,G,-3*G*sin d/4,le_rfl,?_,sharedSample (by rw [abs_of_nonneg p]; linarith)⟩
      rw [abs_le]; norm_num [centre]; constructor <;> linarith
    exact (by decide : (5 : Fin 12).val ≠ (6 : Fin 12).val) ((h _ _ a).symm.trans (h _ _ b))
  · exact fun he => ⟨fun s => rank (contrast s),fun _ _ => recover3 hd hG he⟩
theorem noUniformRadius {d η : ℝ} (hd : 0 ≤ d) (hu : d ≤ π/24) (he : 0 < η) :
    ¬ ∃ D : (ℕ → ℝ) → ℕ, ∀ G : ℝ, 0 < G → ∀ j s, Possible3 j d G η s → D s = j.val := by
  rintro ⟨D,h⟩
  have z := (sharp3 (η := η) he hd hu).mp ⟨D,h η he⟩
  linarith [mul_le_of_le_one_right he.le (sin_le_one d)]

end
end DeepThought.BiasNoise
