import TransferPurity
namespace DeepThought.MasterFlow
open MeasureTheory DeepThought.TransferPurity
open scoped ComplexConjugate Classical
noncomputable section
variable {S : Type*} [Fintype S]

def Herm (p : Matrix S S ℂ) := ∀ i j, p j i = conj (p i j)
def rhs (R : S → S → ℝ) (H p : Matrix S S ℂ) (i j : S) :=
  -Complex.I * ((H*p) i j - (p*H) i j) - (R i j : ℂ)*p i j
def Evolves (R : S → S → ℝ) (H p : ℝ → Matrix S S ℂ) (t : ℝ) :=
  ∀ i j, HasDerivAt (fun s => p s i j) (rhs R (H t) (p t) i j) t
def purity (p : Matrix S S ℂ) := (∑ i, ∑ j, p i j * p j i).re
def loss (R : S → S → ℝ) (p : Matrix S S ℂ) := ∑ i, ∑ j, 2*R i j*‖p i j‖^2
def balance (q : S → ℝ) (p : Matrix S S ℂ) := ∑ i, q i * (p i i).re

theorem real_deriv {f : ℝ → ℂ} {t : ℝ} {z : ℂ} (d : HasDerivAt f z t) :
    HasDerivAt (fun s => (f s).re) z.re t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt t d

theorem cancel (H p : Matrix S S ℂ) :
    (∑ i, ∑ j, ((H*p) i j - (p*H) i j)*p j i) = 0 := by
  have a : Matrix.trace ((H*p - p*H)*p) = 0 := by
    rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_mul_cycle H p p, sub_self]
  simpa only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sub_apply] using a

theorem dissipation (R : S → S → ℝ) (H p : Matrix S S ℂ) (hp : Herm p) :
    -(∑ i, ∑ j, (rhs R H p i j*p j i + p i j*rhs R H p j i)).re = loss R p := by
  have swap : (∑ i, ∑ j, p i j*rhs R H p j i) = ∑ i, ∑ j, rhs R H p i j*p j i := by
    rw [Finset.sum_comm]
    simp only [mul_comm]
  have a : (∑ i, ∑ j, rhs R H p i j*p j i) =
      -(∑ i, ∑ j, (R i j : ℂ)*(p i j*p j i)) := by
    simp only [rhs, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have c := cancel H p
    simp only [sub_mul, Finset.sum_sub_distrib] at c
    rw [c, mul_zero, zero_sub]
  simp only [Finset.sum_add_distrib, swap, a]
  simp only [Complex.add_re, Complex.neg_re,
    Complex.re_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  unfold loss
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hp i j, Complex.mul_conj, Complex.sq_norm]
  simp [Complex.mul_re]
  ring

theorem purity_deriv {R : S → S → ℝ} {H p : ℝ → Matrix S S ℂ} {t : ℝ}
    (ev : Evolves R H p t) (hp : Herm (p t)) :
    HasDerivAt (fun s => -purity (p s)) (loss R (p t)) t := by
  rw [← dissipation R (H t) (p t) hp]
  apply HasDerivAt.neg
  apply real_deriv
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j _
  exact (ev i j).mul (ev j i)

def coupling (q : S → ℝ) (H : Matrix S S ℂ) (k : S × S) : ℂ :=
  (((q k.1 - q k.2)/2 : ℝ) : ℂ)*H k.1 k.2
def coh (q : S → ℝ) (H p : Matrix S S ℂ) (k : S × S) : ℂ :=
  if coupling q H k = 0 then 0 else p k.2 k.1

omit [Fintype S] in
theorem flux (H p : Matrix S S ℂ) (hH : Herm H) (hp : Herm p) (i j : S) :
    (H j i*p i j).im = -(H i j*p j i).im := by
  rw [hp i j, hH i j]
  simp [Complex.mul_im]
  ring

theorem diagonal (R : S → S → ℝ) (H p : Matrix S S ℂ)
    (hH : Herm H) (hp : Herm p) (i : S) (hd : R i i = 0) :
    (rhs R H p i i).re = ∑ j, 2*(H i j*p j i).im := by
  have a (z : ℂ) : (-Complex.I*z).re = z.im := by simp [Complex.mul_re]
  rw [rhs, hd, Complex.ofReal_zero, zero_mul, sub_zero, a, Complex.sub_im,
    Matrix.mul_apply, Matrix.mul_apply, Complex.im_sum, Complex.im_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm (p i j), flux H p hH hp i j]
  ring

theorem flow (q : S → ℝ) (R : S → S → ℝ) (H p : Matrix S S ℂ)
    (hH : Herm H) (hp : Herm p) (hd : ∀ i, R i i = 0) :
    current (coupling q H) (coh q H p) = ∑ i, q i * (rhs R H p i i).re := by
  have e (i j : S) : 2*(coupling q H (i,j)*coh q H p (i,j)).im =
      q i*(H i j*p j i).im - q j*(H i j*p j i).im := by
    have a : coupling q H (i,j)*coh q H p (i,j) = coupling q H (i,j)*p j i := by
      unfold coh
      split <;> simp_all only [zero_mul]
    rw [a, coupling, mul_assoc, Complex.mul_im]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    ring
  have b : (∑ i, ∑ j, q j*(H i j*p j i).im) = -(∑ i, ∑ j, q i*(H i j*p j i).im) := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [flux H p hH hp i j, mul_neg]
  rw [current, Fintype.sum_prod_type]
  simp only [e, Finset.sum_sub_distrib, b, sub_neg_eq_add]
  simp only [fun i => diagonal R H p hH hp i (hd i), Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem balance_deriv (q : S → ℝ) {R : S → S → ℝ} {H p : ℝ → Matrix S S ℂ} {t : ℝ}
    (ev : Evolves R H p t) (hH : Herm (H t)) (hp : Herm (p t)) (hd : ∀ i, R i i = 0) :
    HasDerivAt (fun s => balance q (p s))
      (current (coupling q (H t)) (coh q (H t) (p t))) t := by
  rw [flow q R (H t) (p t) hH hp hd]
  unfold balance
  apply HasDerivAt.fun_sum
  exact fun i _ => (real_deriv (ev i i)).const_mul (q i)

theorem budget (q : S → ℝ) (R : S → S → ℝ) (H p : Matrix S S ℂ) (g : ℝ)
    (hp : Herm p) (hn : ∀ i j, 0 ≤ R i j)
    (gap : ∀ i j, coupling q H (i,j) ≠ 0 → g ≤ R i j) :
    cost (fun _ => g/2) (coh q H p) ≤ loss R p := by
  rw [cost, Fintype.sum_prod_type, loss]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  unfold coh
  split
  · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (hn i j)) (sq_nonneg _)
  · rename_i h
    change 4*(g/2)*‖p j i‖^2 ≤ _
    rw [hp i j, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_right (by linarith [gap i j h]) (sq_nonneg _)

theorem master_transfer (q : S → ℝ) (R : S → S → ℝ) (H p : ℝ → Matrix S S ℂ)
    (T g : ℝ) (ht : 0 ≤ T) (hg : 0 < g)
    (hd : ∀ i, R i i = 0) (hn : ∀ i j, 0 ≤ R i j)
    (ev : ∀ t ∈ Set.uIcc 0 T, Evolves R H p t)
    (hp : ∀ t ∈ Set.uIcc 0 T, Herm (p t))
    (hH : ∀ t ∈ Set.uIcc 0 T, Herm (H t))
    (gap : ∀ t ∈ Set.Icc 0 T, ∀ i j, coupling q (H t) (i,j) ≠ 0 → g ≤ R i j)
    (ic : IntervalIntegrable (fun t => current (coupling q (H t)) (coh q (H t) (p t))) volume 0 T)
    (il : IntervalIntegrable (fun t => loss R (p t)) volume 0 T)
    (idrive : IntervalIntegrable (fun t => drive (coupling q (H t))) volume 0 T)
    (he : 0 < ∫ t in (0:ℝ)..T, drive (coupling q (H t))) :
    g*(balance q (p T) - balance q (p 0))^2 ≤
      2*(∫ t in (0:ℝ)..T, drive (coupling q (H t))) * (purity (p 0) - purity (p T)) := by
  have a := transfer T (g/2) ht (by positivity)
    (fun t => coupling q (H t)) (fun t => coh q (H t) (p t)) (fun _ => g/2)
    (fun _ => le_rfl) (fun t => balance q (p t)) (fun t => purity (p t))
    (fun t => loss R (p t))
    (fun t h => balance_deriv q (ev t h) (hH t h) (hp t h) hd)
    (fun t h => purity_deriv (ev t h) (hp t h))
    (fun t h => budget q R (H t) (p t) g (hp t (by rwa [Set.uIcc_of_le ht])) hn (gap t h))
    ic il idrive he
  linarith only [a]

end
end DeepThought.MasterFlow
