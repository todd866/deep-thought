import PhaseSpectrum

namespace DeepThought.PhaseBit
open Complex DeepThought.PhaseSpectrum DeepThought.PhaseNerve DeepThought.PhaseAmplify
open DeepThought.PhaseDrift (Reports)
open scoped ComplexConjugate
noncomputable section
variable {m n : ℕ}

def centre (m : ℕ) : ℝ := ((m:ℝ)-1)/(800*m)
def angle (m j : ℕ) (t : ℝ) := t*((j:ℝ)/(400*m)-centre m)
def gain (m : ℕ) (t : ℝ) := ∑ j ∈ Finset.range m, Real.cos (angle m j t)

theorem centred (m : ℕ) (t : ℝ) :
    factor m t = (gain m t : ℂ) * wave t (centre m) := by
  have h : ∑ j ∈ Finset.range m, Real.sin (angle m j t) = 0 := by
    have r := Finset.sum_range_reflect (fun j => Real.sin (angle m j t)) m
    have e : ∑ j ∈ Finset.range m, Real.sin (angle m (m-1-j) t) =
        ∑ j ∈ Finset.range m, -Real.sin (angle m j t) := by
      apply Finset.sum_congr rfl
      intro j hj
      have h := Finset.mem_range.mp hj
      rw [← Real.sin_neg]
      congr 1
      unfold angle centre
      rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [Finset.sum_neg_distrib] at e
    linarith
  have u : ∑ j ∈ Finset.range m, exp (↑(angle m j t)*I) = (gain m t : ℂ) := by
    apply Complex.ext
    · rw [ofReal_re,re_sum]; simp only [exp_ofReal_mul_I_re,gain]
    · simp [im_sum,exp_ofReal_mul_I_im,h]
  rw [← u,Finset.sum_mul,factor]
  apply Finset.sum_congr rfl
  intro j _
  rw [ratio,← exp_nat_mul,wave,← exp_add,angle]
  push_cast
  congr 1
  ring

theorem bounds (hm : 0 < m) (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 2*freq) :
    4*(m:ℝ)/5 ≤ gain m t ∧ gain m t ≤ m := by
  constructor
  · calc
      _ = ∑ _j ∈ Finset.range m, (4/5:ℝ) := by simp; ring
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j hj
        have jm : (j:ℝ)+1 ≤ m := by exact_mod_cast Finset.mem_range.mp hj
        have a : |angle m j t| ≤ Real.pi/6 := by
          unfold angle centre
          rw [show t*((j:ℝ)/(400*m)-((m:ℝ)-1)/(800*m)) =
            t*(2*j-m+1)/(800*m) by ring,abs_div,abs_of_pos (by positivity : (0:ℝ)<800*m),
            abs_mul,abs_of_nonneg lo,div_le_iff₀ (by positivity)]
          have b : |2*(j:ℝ)-m+1| ≤ m := abs_le.mpr (by constructor <;> linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)])
          unfold freq at hi
          apply le_trans (mul_le_mul hi b (abs_nonneg _) (by positivity))
          nlinarith [mul_nonneg Real.pi_pos.le (Nat.cast_nonneg m : (0:ℝ) ≤ m)]
        rw [← Real.cos_abs]
        apply le_trans _ (Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
          (by linarith [Real.pi_pos]) a)
        rw [Real.cos_pi_div_six]
        nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg 3]
  · calc
      _ ≤ ∑ _j ∈ Finset.range m, (1:ℝ) := Finset.sum_le_sum fun _ _ => Real.cos_le_one _
      _ = _ := by simp

def weight (m : ℕ) := gain m freq ^ 2 * gain m (2*freq)

theorem weightBounds (hm : 0 < m) : (m:ℝ)^3/2 ≤ weight m ∧ weight m ≤ (m:ℝ)^3 := by
  have p : 0 < freq := by unfold freq; positivity
  obtain ⟨a,b⟩ := bounds hm freq p.le (by linarith)
  obtain ⟨c,d⟩ := bounds hm (2*freq) (by positivity) le_rfl
  have h : 0 ≤ gain m (2*freq) := by linarith
  have g : 0 ≤ gain m freq := by linarith
  unfold weight
  constructor
  · calc
      _ ≤ (4*(m:ℝ)/5)^2 * (4*m/5) := by nlinarith [show (0:ℝ) ≤ (m:ℝ)^3 by positivity]
      _ ≤ _ := by gcongr
  · calc
      _ ≤ (m:ℝ)^2 * m := by gcongr
      _ = _ := by ring

theorem splitTriple (hm : 0 < m) (x : Seven) :
    triple (layout m x) freq =
      (poly x root ^ 2 * conj (poly x (root^2))) * (weight m : ℂ) := by
  have cancel : wave freq (centre m) ^ 2 * conj (wave (2*freq) (centre m)) = 1 := by
    have h : wave freq (centre m) ^ 2 = wave (2*freq) (centre m) := by
      unfold wave
      rw [← exp_nat_mul]
      push_cast
      congr 1
      ring
    rw [h,pair,sub_self]
    simp [wave]
  rw [triple,expand hm,expand hm,PhaseSpectrum.harmonic,show wave freq (1/100) = root by rfl,
    centred,centred,map_mul,map_mul,conj_ofReal,weight]
  push_cast
  linear_combination poly x root ^ 2 * conj (poly x (root^2)) *
    (gain m freq : ℂ)^2 * (gain m (2*freq) : ℂ) * cancel

theorem readings (hm : 0 < m) :
    (triple (layout m left) freq).re = 34 * weight m ∧
    (triple (layout m right) freq).re = 10 * weight m := by
  have r : conj root = 1-root := by
    apply Complex.ext <;> norm_num [realPart]
  have a : (3+root)^2 * conj (2+root) = 31+6*root := by
    rw [map_add,map_ofNat,r]
    linear_combination (-root-4)*relation
  have b : (1+3*root)^2 * conj (2+root) = -9+38*root := by
    rw [map_add,map_ofNat,r]
    linear_combination (-9*root+12)*relation
  rw [splitTriple hm,splitTriple hm,valueA1,valueA2,valueB1,valueB2,a,b]
  norm_num [mul_re,realPart]

theorem margins (hm : 0 < m) :
    17/343 ≤ (normal (layout m left)).re ∧ (normal (layout m right)).re ≤ 10/343 := by
  have e (y : Reports (7*m)) : (normal y).re =
      (triple y freq).re / (7*(m:ℝ))^3 := by
    unfold normal
    rw [← ofReal_natCast,← ofReal_pow,div_ofReal_re]
    push_cast
    rfl
  rw [e,e,(readings hm).1,(readings hm).2,le_div_iff₀ (by positivity),
    div_le_iff₀ (by positivity)]
  constructor <;> linarith [(weightBounds hm).1,(weightBounds hm).2]

def phaseBit (z : ℝ) : Bool := decide (27/686 < z)
def budget (m : ℕ) (bit : Bool) := if bit then 5*m+2 else 6*m+1

theorem classify (hm : 0 < m) (z : ℝ) :
    (|z - (normal (layout m left)).re| < 1/98 → phaseBit z = true) ∧
    (|z - (normal (layout m right)).re| < 1/98 → phaseBit z = false) := by
  obtain ⟨a,b⟩ := margins hm
  constructor <;> intro h <;> simp only [phaseBit,decide_eq_true_eq,decide_eq_false_iff_not]
    <;> linarith [(abs_lt.mp h).1,(abs_lt.mp h).2]

open DeepThought.PhaseSpacing (works)

theorem optimal (hm : 2 ≤ m) (x : Seven) (hx : x = left ∨ x = right)
    (z : ℝ) (hz : |z - (normal (layout m x)).re| < 1/98) (k : ℕ) :
    (∃ E, works (1/5) (3/10) (17/400) (layout m x) (k:=k) E) ↔
    budget m (phaseBit z) ≤ k := by
  have c := classify (show 0 < m by omega) z
  rcases hx with rfl | rfl
  · rw [c.1 hz]; exact (price hm k).1
  · rw [c.2 hz]; exact (price hm k).2

end
end DeepThought.PhaseBit
