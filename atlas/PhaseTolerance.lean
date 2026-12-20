import PhaseBit

namespace DeepThought.PhaseTolerance
open Complex DeepThought.PhaseSpectrum DeepThought.PhaseNerve DeepThought.PhaseAmplify
open DeepThought.PhaseDrift (Reports)
open DeepThought.PhaseSpacing (works near)
open DeepThought.PhaseBit (phaseBit budget)
open scoped ComplexConjugate
noncomputable section
variable {m n : ℕ}

def mode (y : Reports n) (i j k : Fin n) := Real.cos (freq*(y i+y j-2*y k))

theorem average (y : Reports n) :
    (normal y).re = (∑ i, ∑ j, ∑ k, mode y i j k) / (n:ℝ)^3 := by
  rw [normal,← ofReal_natCast,← ofReal_pow,div_ofReal_re,triple,sq,amplitude,amplitude,
    map_sum,Finset.sum_mul,Finset.sum_mul,re_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum _ _ (wave freq (y i)),Finset.sum_mul,re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum,re_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [wave,wave,wave,← exp_conj,← exp_add,← exp_add,mode,
    ← exp_ofReal_mul_I_re]
  simp only [map_mul,map_ofNat,conj_ofReal,conj_I,ofReal_sub,ofReal_add,ofReal_mul,ofReal_ofNat]
  congr 2
  ring

def error (y z : Reports n) := (∑ i, |y i-z i|) / (n:ℝ)

theorem sensitivity (hn : 0 < n) (y z : Reports n) :
    |(normal y).re - (normal z).re| ≤ 4*freq*error y z := by
  have p : 0 < freq := by unfold freq; positivity
  rw [average,average,← sub_div,abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)^3),
    div_le_iff₀ (by positivity)]
  simp only [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, ∑ j, ∑ k, freq * (|y i-z i| + |y j-z j| + 2*|y k-z k|) := by
      apply le_trans (Finset.abs_sum_le_sum_abs _ _)
      apply Finset.sum_le_sum
      intro i _
      apply le_trans (Finset.abs_sum_le_sum_abs _ _)
      apply Finset.sum_le_sum
      intro j _
      apply le_trans (Finset.abs_sum_le_sum_abs _ _)
      apply Finset.sum_le_sum
      intro k _
      apply le_trans (Real.abs_cos_sub_cos_le _ _)
      rw [← mul_sub,abs_mul,abs_of_pos p]
      apply mul_le_mul_of_nonneg_left _ p.le
      rw [show y i+y j-2*y k-(z i+z j-2*z k) =
        (y i-z i)+(y j-z j)-2*(y k-z k) by ring]
      apply le_trans (abs_sub _ _)
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact add_le_add_left (abs_add_le _ _) _
    _ = _ := by
      simp only [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,
        Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,error]
      field_simp
      ring

def close (y : Reports (7*m)) (x : Seven) :=
  ∀ i, |y i - layout m x i| ≤ 1/800

theorem edges (hm : 0 < m) {x : Seven} {y : Reports (7*m)} (h : close y x)
    (i j : Fin (7*m)) :
    y j - y i < 2*(17/400) ↔ x (group j) < x (group i)+9 := by
  have a := abs_le.mp (h i)
  have b := abs_le.mp (h j)
  unfold layout at a b
  have c := small hm i
  have d := small hm j
  constructor
  · intro l
    by_contra! h'
    have t : (x (group i):ℝ)+9 ≤ x (group j) := by exact_mod_cast h'
    linarith
  · intro h'
    have t : (x (group j):ℝ) ≤ x (group i)+8 := by
      exact_mod_cast (show x (group j) ≤ x (group i)+8 by omega)
    linarith

theorem preserve (hm : 0 < m) {x stop : Seven} (v : valid x stop)
    {y : Reports (7*m)} (mono : Monotone y) (h : close y x) (k : ℕ) :
    (∃ E, works (1/5) (3/10) (17/400) y (k:=k) E) ↔
    (∃ E, works (1/5) (3/10) (17/400) (layout m x) (k:=k) E) := by
  have hy (i : Fin (7*m)) : |y i| ≤ 1/5 := by
    have a : (x (group i):ℝ) ≤ 12 := by exact_mod_cast v.2.1 (group i)
    have p : 0 ≤ (x (group i):ℝ) := by positivity
    have e := abs_le.mp (h i)
    unfold layout at e
    rw [abs_le]
    constructor <;> linarith [(small hm i).1,(small hm i).2]
  have same : near y (17/400) = near (layout m x) (17/400) := by
    funext i
    ext j
    have r : close (layout m x) x := by intro u; simp
    simp only [near,Finset.mem_filter,edges hm h,edges hm r]
  rw [DeepThought.PhaseSpacing.bits hy mono (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) k, same,cost hm v k]
  rfl

theorem stable (hm : 2 ≤ m) (x : Seven) (hx : x = left ∨ x = right)
    (y : Reports (7*m)) (mono : Monotone y) (h : close y x) (z : ℝ)
    (noise : |z - (normal y).re| + 4*freq*error y (layout m x) < 1/98) (k : ℕ) :
    (∃ E, works (1/5) (3/10) (17/400) y (k:=k) E) ↔ budget m (phaseBit z) ≤ k := by
  have p : 0 < m := by omega
  have e : |z - (normal (layout m x)).re| < 1/98 := by
    apply lt_of_le_of_lt (abs_sub_le z (normal y).re _)
    exact lt_of_le_of_lt (add_le_add le_rfl (sensitivity (by positivity) y (layout m x))) noise
  apply Iff.trans _ (DeepThought.PhaseBit.optimal hm x hx z e k)
  rcases hx with rfl | rfl
  · exact preserve p checked.1 mono h k
  · exact preserve p checked.2 mono h k

end
end DeepThought.PhaseTolerance
