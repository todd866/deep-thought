import EchoJets
noncomputable section
namespace DeepThought.EchoMoments
open AlignedTail ShrinkingEcho EchoJets Finset

theorem jetDerivative {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    iteratedDeriv (n+1) f 0 = (n+1:ℂ)*iteratedDeriv n (dslope f 0) 0 := by
  have e : id * dslope f 0 = f - fun _ => f 0 := by
    funext x
    simpa using sub_smul_dslope f 0 x
  have h := iteratedDeriv_mul (n:=n+1) (f:=id) (x:=(0:ℂ)) contDiffAt_id
    (hf.dslope 0).contDiffAt
  rw [e,iteratedDeriv_sub hf.contDiffAt contDiffAt_const,Finset.sum_eq_single 1] at h
  · simpa [iteratedDeriv_id,iteratedDeriv_succ',deriv_const] using h
  · intro i _ hi
    simp [iteratedDeriv_id,hi]
  · simp

theorem normalise {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    iteratedDeriv n f 0 = (n.factorial:ℂ) * jet f n 0 := by
  induction n generalizing f with
  | zero => simp [jet]
  | succ n ih =>
    have shift (k : ℕ) : jet (dslope f 0) k = jet f (k+1) := by
      induction k with
      | zero => rfl
      | succ k h => rw [jet,h]; rfl
    rw [jetDerivative hf,ih (hf.dslope 0),shift,Nat.factorial_succ]
    push_cast
    ring

def term (c : ℕ → ℝ) (k j : ℕ) (z : ℂ) :=
  (w j:ℂ)^(k+1) * c j * Complex.sin (w j*z + k*(Real.pi:ℂ)/2)

theorem bound {c : ℕ → ℝ} (hc : bounded c) (k j : ℕ) (z : ℂ) (R : ℝ) (hz : ‖z‖ ≤ R) :
    ‖term c k j z‖ ≤ w j * Real.exp (R + ‖(k:ℂ)*(Real.pi:ℂ)/2‖) := by
  have small : w j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have e : ‖(w j:ℂ)*z‖ ≤ R := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (pos _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) small).trans hz
  unfold term
  rw [norm_mul,norm_mul,norm_pow,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos (pos _)]
  apply mul_le_mul _ ((sinBound _).trans (Real.exp_le_exp.mpr
    ((norm_add_le _ _).trans (add_le_add_left e _)))) (norm_nonneg _) (pos j).le
  rw [pow_succ]
  exact (mul_le_of_le_one_right (by have := pos j; positivity) (hc j)).trans
    (mul_le_of_le_one_left (pos j).le (pow_le_one₀ (pos j).le small))

set_option maxHeartbeats 1000000 in
theorem derive {c : ℕ → ℝ} (hc : bounded c) (k : ℕ) (z : ℂ) :
    iteratedDeriv k (whole c) z = ∑' j, term c k j z := by
  induction k generalizing z with
  | zero => simp [whole,term,tone]
  | succ k ih =>
    have idn : iteratedDeriv k (whole c) = fun x => ∑' j, term c k j x := funext ih
    rw [iteratedDeriv_succ,idn]
    let R := ‖z‖+1
    have hz : z ∈ Metric.ball (0:ℂ) R := by simp [Metric.mem_ball,R]
    have g (n : ℕ) : Summable (fun j => w j * Real.exp (R + ‖(n:ℂ)*(Real.pi:ℂ)/2‖)) := by
      simpa using ((geo 0).mul_right (Real.exp (R + ‖(n:ℂ)*(Real.pi:ℂ)/2‖))).summable
    apply HasDerivAt.deriv
    apply hasDerivAt_tsum_of_isPreconnected (g:=term c k) (g':=term c (k+1))
      (g (k+1)) Metric.isOpen_ball (convex_ball _ _).isPreconnected _ _ hz _ hz
    · intro i x _
      have h := (((hasDerivAt_id' x).const_mul (w i:ℂ)).add_const (k*(Real.pi:ℂ)/2)).csin
      convert h.const_mul ((w i:ℂ)^(k+1)*c i) using 1
      · rfl
      unfold term
      rw [show (w i:ℂ)*x + ((k+1:ℕ):ℂ)*(Real.pi:ℂ)/2 =
        (w i:ℂ)*x + k*(Real.pi:ℂ)/2 + (Real.pi:ℂ)/2 by push_cast; ring,
        Complex.sin_add_pi_div_two,pow_succ _ (k+1)]
      ring
    · intro i x hx
      exact bound hc _ _ _ _ (le_of_lt (by simpa [Metric.mem_ball] using hx))
    · exact Summable.of_norm ((g k).of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun i => bound hc _ i z R (by unfold R; linarith)))

def moment (c : ℕ → ℝ) (m : ℕ) := ∑' j, (w j ^ 2)^(m+1)*c j

theorem formula {c : ℕ → ℝ} (hc : bounded c) (m : ℕ) :
    ((2*m+1).factorial:ℂ) * coeff c (2*m+1) = (-1:ℂ)^m * (moment c m:ℂ) := by
  unfold coeff
  rw [← normalise ((entire hc).analyticAt 0),derive hc,moment,Complex.ofReal_tsum,← tsum_mul_left]
  apply tsum_congr
  intro j
  have s : Complex.sin (((2*m+1:ℕ):ℂ)*(Real.pi:ℂ)/2) = (-1:ℂ)^m := by
    rw [show ((2*m+1:ℕ):ℂ)*(Real.pi:ℂ)/2 = m*(Real.pi:ℂ)+(Real.pi:ℂ)/2 by push_cast; ring,
        Complex.sin_add_pi_div_two]
    simpa using congrArg Complex.ofReal (Real.cos_nat_mul_pi m)
  unfold term
  rw [mul_zero,zero_add,s,show 2*m+1+1 = 2*(m+1) by omega,pow_mul]
  push_cast
  ring

theorem equal {c b : ℕ → ℝ} (hc : bounded c) (hb : bounded b) (m : ℕ) :
    coeff c (2*m+1) = coeff b (2*m+1) ↔ moment c m = moment b m := by
  rw [← mul_right_inj' (by exact_mod_cast Nat.factorial_ne_zero (2*m+1) : ((2*m+1).factorial:ℂ) ≠ 0),formula hc,formula hb,
      mul_right_inj' (by simp : (-1:ℂ)^m ≠ 0),Complex.ofReal_inj]

theorem observable {p : ℝ} (hp : 0 < p) {c b : ℕ → ℝ} (hc : bounded c) (hb : bounded b) :
    share (EchoCriterion.powerDelay p) c b ↔
    ∀ m : ℕ, 2*p*(2*(m:ℝ)+1) ≤ 1 → moment c m = moment b m := by
  rw [oddOrders hp hc hb]
  simp only [equal hc hb]

variable {n : ℕ}

def bank (x : Fin n → ℝ) (j : ℕ) := if h : j < n then x ⟨j,h⟩ else 0

def control (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun x m := ∑ i : Fin n, (w i.val ^ 2)^(m.val+1) * x i
  map_add' x y := by ext; simp [mul_add,sum_add_distrib]
  map_smul' a x := by ext; simp [mul_sum,mul_left_comm]

theorem realised (x : Fin n → ℝ) (m : Fin n) :
    moment (bank x) m.val = control n x m := by
  unfold moment
  rw [tsum_eq_sum (s:=range n), ← Fin.sum_univ_eq_sum_range]
  · simp [bank,control]
  · intro j hj
    simp [bank,mt mem_range.mpr hj]

theorem independent (n : ℕ) : Function.Bijective (control n) := by
  let v := fun i : Fin n => w i.val ^ 2
  have hv : Function.Injective v := by
    intro i j h
    have e : w i.val = w j.val := by
      change w i.val ^ 2 = w j.val ^ 2 at h
      nlinarith [pos i.val,pos j.val]
    exact Fin.ext ((pow_right_strictAnti₀ (by norm_num : (0:ℝ)<1/5)
      (by norm_num : (1:ℝ)/5<1)).injective e)
  have inv : Function.Injective (Matrix.vandermonde v).transpose.mulVec := by
    rw [Matrix.mulVec_injective_iff_isUnit,Matrix.isUnit_iff_isUnit_det,
        Matrix.det_transpose,isUnit_iff_ne_zero,Matrix.det_vandermonde_ne_zero_iff]
    exact hv
  have factor (x : Fin n → ℝ) : control n x =
      (Matrix.vandermonde v).transpose.mulVec (fun i => v i * x i) := by
    funext m
    simp [control,Matrix.mulVec,dotProduct,v,pow_succ,mul_assoc]
  have inj : Function.Injective (control n) := by
    intro x y e
    rw [factor,factor] at e
    funext i
    exact mul_left_cancel₀ (pow_ne_zero 2 (pos i.val).ne') (congrFun (inv e) i)
  exact ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩

theorem interiorBox (n : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y : Fin n → ℝ, ‖y‖ < ε →
      ∃ c : ℕ → ℝ, bounded c ∧ (∀ j ≥ n, c j = 0) ∧
        ∀ i : Fin n, moment c i.val = y i := by
  let L := (LinearEquiv.ofBijective (control n) (independent n)).toContinuousLinearEquiv
  have h := L.symm.continuous.continuousAt (x:=0)
  obtain ⟨ε,he,near⟩ := Metric.continuousAt_iff.mp h 1 (by norm_num)
  refine ⟨ε,he,?_⟩
  intro y hy
  have b : ‖L.symm y‖ < 1 := by simpa using near (x:=y) (by simpa using hy)
  refine ⟨bank (L.symm y),?_,fun j hj => by simp [bank,not_lt.mpr hj],?_⟩
  · intro j
    unfold bank
    split
    · rename_i hj
      simpa using (norm_le_pi_norm (L.symm y) (⟨j,hj⟩ : Fin n)).trans b.le
    · norm_num
  · intro i
    rw [realised]
    exact congrFun (L.apply_symm_apply y) i

end DeepThought.EchoMoments
