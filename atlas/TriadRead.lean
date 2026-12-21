import RankNoise
namespace DeepThought.TriadRead
open DeepThought.PulseRank DeepThought.RankNoise Real
noncomputable section

abbrev Triple := ℝ × ℝ × ℝ
def bank (x g b : ℝ) : Triple :=
  (g*sin x+b, -g*sin (x+π/3)+b, -g*sin (x-π/3)+b)
def project (s : Triple) (y : ℝ) :=
  (2/3:ℝ)*(s.1*cos y - s.2.1*cos (y+π/3) - s.2.2*cos (y-π/3))
def contrast (s : Triple) (i : ℕ) := project s ((i+1:ℝ)*(π/12)-π/2)

theorem exactPhase (x g b y : ℝ) : project (bank x g b) y = g*sin (x-y) := by
  simp only [project,bank,sin_add,sin_sub,cos_add,cos_sub,cos_pi_div_three,sin_pi_div_three]
  linear_combination ((-g*cos x*sin y : ℝ)/3) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)

theorem weight (y : ℝ) : |cos y| + |cos (y+π/3)| + |cos (y-π/3)| ≤ 2 := by
  have eq : cos y = cos (y+π/3) + cos (y-π/3) := by
    rw [cos_add,cos_sub,cos_pi_div_three]
    ring
  have a := abs_le.mp (abs_cos_le_one y)
  have b := abs_le.mp (abs_cos_le_one (y+π/3))
  have c := abs_le.mp (abs_cos_le_one (y-π/3))
  simp only [abs_eq_max_neg]
  grind

def Near (s u : Triple) (η : ℝ) :=
  |s.1-u.1| < η ∧ |s.2.1-u.2.1| < η ∧ |s.2.2-u.2.2| < η

theorem amplify {s u : Triple} {η : ℝ} (h : Near s u η) (y : ℝ) :
    |project s y - project u y| < 4*η/3 := by
  let m := max |s.1-u.1| (max |s.2.1-u.2.1| |s.2.2-u.2.2|)
  have hm : m < η := max_lt h.1 (max_lt h.2.1 h.2.2)
  have a : |s.1-u.1| ≤ m := le_max_left _ _
  have b : |s.2.1-u.2.1| ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
  have c : |s.2.2-u.2.2| ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
  have eq : project s y - project u y = (2/3:ℝ)*(((s.1-u.1)*cos y -
      (s.2.1-u.2.1)*cos (y+π/3)) - (s.2.2-u.2.2)*cos (y-π/3)) := by unfold project; ring
  rw [eq,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2/3)]
  have v := abs_sub ((s.1-u.1)*cos y - (s.2.1-u.2.1)*cos (y+π/3)) ((s.2.2-u.2.2)*cos (y-π/3))
  have w := abs_sub ((s.1-u.1)*cos y) ((s.2.1-u.2.1)*cos (y+π/3))
  rw [abs_mul,abs_mul] at w
  rw [abs_mul] at v
  linarith [mul_le_mul_of_nonneg_left (weight y) ((abs_nonneg _).trans a),
    mul_le_mul_of_nonneg_right a (abs_nonneg (cos y)),
    mul_le_mul_of_nonneg_right b (abs_nonneg (cos (y+π/3))),
    mul_le_mul_of_nonneg_right c (abs_nonneg (cos (y-π/3)))]

def Possible3 (j : Fin 12) (d G η : ℝ) (s : Triple) :=
  ∃ t g b, G ≤ g ∧ |t-centre j.val| ≤ π/24-d ∧ Near s (bank (t-π/2) g b) η

theorem recover3 {j : Fin 12} {d G η : ℝ} {s : Triple}
    (hd : 0 ≤ d) (hG : 0 < G) (he : η ≤ 3*G*sin d/4)
    (h : Possible3 j d G η s) : rank (contrast s) = j.val := by
  obtain ⟨t,g,b,hg,ht,hs⟩ := h
  have gp := hG.trans_le hg
  have pos := sin_nonneg_of_nonneg_of_le_pi hd (by linarith [abs_nonneg (t-centre j.val),pi_pos])
  have test (i : ℕ) (hi : i < 11) : 0 < contrast s i ↔ i < j.val := by
    have z := amplify hs ((i+1:ℝ)*(π/12)-π/2)
    rw [exactPhase,sub_sub_sub_cancel_right] at z
    change |contrast s i - g * signal t i| < 4*η/3 at z
    rw [← div_pos_iff_of_pos_right gp]
    apply signGuard hd _ _ j.isLt hi ht
    rw [div_sub' gp.ne', abs_div, abs_of_pos gp, div_lt_iff₀ gp]
    linarith [mul_le_mul_of_nonneg_right hg pos]
  have e : (Finset.range 11).filter (fun i => 0 < contrast s i) = Finset.range j.val := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range]
    exact ⟨fun h => (test i h.1).mp h.2,fun h => ⟨by omega,(test i (by omega)).mpr h⟩⟩
  rw [rank,e,Finset.card_range]

def middle (G d : ℝ) : Triple := (0,-G*cos d*sin (π/3),G*cos d*sin (π/3))

theorem sharedSample {G d η : ℝ} (h : 3*|G*sin d| < 4*η) :
    Near (middle G d) (bank d G (-G*sin d/4)) η := by
  have v : |G*sin d| < 4*η/3 := by linarith
  rw [abs_lt] at v
  simp only [Near,middle,bank,sin_add,sin_sub,cos_pi_div_three,abs_lt]
  constructor
  · constructor <;> linarith
  · constructor <;> constructor <;> linarith

theorem sharp3 {G d η : ℝ} (hG : 0 < G) (hd : 0 ≤ d) (hu : d ≤ π/24) :
    (∃ D : Triple → ℕ, ∀ j s, Possible3 j d G η s → D s = j.val) ↔ η ≤ 3*G*sin d/4 := by
  constructor
  · rintro ⟨D,h⟩
    by_contra! e
    have p := mul_nonneg hG.le (sin_nonneg_of_nonneg_of_le_pi hd (by linarith [pi_pos]))
    have a : Possible3 5 d G η (middle G d) := by
      refine ⟨π/2+(-d),G,-G*sin (-d)/4,le_rfl,?_,?_⟩
      · rw [abs_le]; norm_num [centre]; constructor <;> linarith
      · have z := sharedSample (G := G) (d := -d) (η := η) (by rw [sin_neg,mul_neg,abs_neg,abs_of_nonneg p]; linarith)
        rw [show middle G (-d) = middle G d by simp [middle]] at z
        rw [add_sub_cancel_left]
        exact z
    have b : Possible3 6 d G η (middle G d) := by
      refine ⟨π/2+d,G,-G*sin d/4,le_rfl,?_,?_⟩
      · rw [abs_le]; norm_num [centre]; constructor <;> linarith
      · rw [add_sub_cancel_left]
        exact sharedSample (by rw [abs_of_nonneg p]; linarith)
    exact (by decide : (5 : Fin 12).val ≠ (6 : Fin 12).val) ((h _ _ a).symm.trans (h _ _ b))
  · exact fun he => ⟨fun s => rank (contrast s),fun _ _ => recover3 hd hG he⟩
end
end DeepThought.TriadRead
