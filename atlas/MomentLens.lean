import MomentTrace
noncomputable section
namespace DeepThought.MomentLens
open AlignedTail EchoMoments MomentWidth MomentRoute MomentCascade Real Finset Filter Topology

def lens (L j : ℕ) := x (j+(j-L)^2)
def read (L r : ℕ) (a : Bank) := ∑' j, lens L (r+j)*a j

theorem leading (L j : ℕ) (h : j ≤ L) : lens L j = x j := by
  simp [lens,Nat.sub_eq_zero_of_le h]

theorem light (L r j : ℕ) : 0 < lens L (r+j) ∧ lens L (r+j) ≤ x j := by
  exact ⟨positive _,pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/25)
    (by norm_num) (by omega)⟩

theorem total : HasSum x (25/24) := by
  rw [show (25/24:ℝ) = (1-1/25)⁻¹ by norm_num]
  exact hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/25) (by norm_num)

theorem sums (L r : ℕ) {a : Bank} (h : ∀ j, |a j| ≤ 4) :
    HasSum (fun j => lens L (r+j)*a j) (read L r a) := by
  apply Summable.hasSum
  apply Summable.of_norm
  apply (total.summable.mul_right 4).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro j
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (light L r j).1]
  exact mul_le_mul (light L r j).2 (h j) (abs_nonneg _) (positive _).le

theorem slope (L r : ℕ) {a : Bank} (ha : bounded a) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u => read L r (evolve 0 a u))
      (read L (r+1) (evolve 0 a t) - read L r (evolve 0 a t)) t := by
  have bound (u : ℝ) (hu : 0 < u) (j : ℕ) : |evolve 0 a u j| ≤ 2 := by
    simpa using controlled (b:=0) (by norm_num) ha hu.le j
  have prevB (u : ℝ) (hu : 0 < u) (j : ℕ) : |prev 0 (evolve 0 a u) j| ≤ 2 := by
    cases j with
    | zero => norm_num [prev]
    | succ n => exact bound u hu n
  have p := sums L r (a:=prev 0 (evolve 0 a t)) (fun j => by linarith [prevB t ht j])
  have q := sums L r (a:=evolve 0 a t) (fun j => by linarith [bound t ht j])
  have eq : read L r (prev 0 (evolve 0 a t)) = read L (r+1) (evolve 0 a t) := by
    rw [← p.tsum_eq,p.summable.tsum_eq_zero_add]
    simp only [prev,mul_zero,zero_add]
    apply tsum_congr
    intro j
    rw [show r+(j+1) = r+1+j by omega]
  rw [← eq,← (p.sub q).tsum_eq]
  apply hasDerivAt_tsum_of_isPreconnected
    (g:=fun j u => lens L (r+j)*evolve 0 a u j)
    (g':=fun j u => lens L (r+j)*prev 0 (evolve 0 a u) j - lens L (r+j)*evolve 0 a u j)
    (total.summable.mul_right 4) isOpen_Ioi (convex_Ioi (0:ℝ)).isPreconnected
    _ _ (show t ∈ Set.Ioi (0:ℝ) from ht) q.summable ht
  · intro j u _
    rw [← mul_sub]
    exact (solves 0 a j u).const_mul _
  · intro j u hu
    rw [← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_pos (light L r j).1]
    apply mul_le_mul (light L r j).2 _ (abs_nonneg _) (positive _).le
    exact (abs_sub _ _).trans (by linarith [bound u hu j,prevB u hu j])

theorem shifts (L : ℕ) {a c : Bank} (ha : bounded a) (hc : bounded c)
    {T : ℝ} (same : ∀ t ∈ Set.Ioo 0 T, read L 0 (evolve 0 a t) = read L 0 (evolve 0 c t))
    (r : ℕ) : ∀ t ∈ Set.Ioo 0 T, read L r (evolve 0 a t) = read L r (evolve 0 c t) := by
  induction r with
  | zero => exact same
  | succ r ih =>
    intro t ht
    have e := (slope L r ha ht.1).unique ((slope L r hc ht.1).congr_of_eventuallyEq
      (isOpen_Ioo.eventually_mem ht |>.mono ih))
    linarith [ih t ht]

theorem decay (L s n j : ℕ) :
    lens L (L+s+(j+(n+1))) ≤ lens L (L+s+n) * x s * x j := by
  unfold lens x
  rw [← pow_add,← pow_add]
  apply pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/25) (by norm_num)
  rw [show L+s+n-L = s+n by omega,show L+s+(j+(n+1))-L = s+j+n+1 by omega]
  nlinarith [Nat.zero_le (s*j),Nat.zero_le (j*n),Nat.zero_le (j*j)]

theorem separates (L : ℕ) {a : Bank} (ha : ∀ j, |a j| ≤ 4)
    (z : ∀ r, read L r a = 0) (n : ℕ) : a n = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have bound (s : ℕ) : |a n| ≤ x s * (25/24*4) := by
      have h := sums L (L+s) ha
      have r := (h.summable.sum_add_tsum_nat_add (n+1)).trans (h.tsum_eq.trans (z _))
      rw [Finset.sum_range_succ,Finset.sum_eq_zero (fun i hi => by
        rw [ih i (mem_range.mp hi),mul_zero]),zero_add] at r
      have q := (summable_nat_add_iff (f:=fun j => lens L (L+s+j)*a j) (n+1)).mpr h.summable
      have e := q.hasSum.norm_le_of_bounded
        ((total.mul_right 4).mul_left (lens L (L+s+n)*x s)) (by
          intro j
          rw [Real.norm_eq_abs,abs_mul,abs_of_pos (light L (L+s) _).1,← mul_assoc]
          exact mul_le_mul (decay L s n j) (ha _) (abs_nonneg _)
            (mul_nonneg (mul_nonneg (light L (L+s) n).1.le (positive _).le) (positive _).le))
      rw [Real.norm_eq_abs,show (∑' j, lens L (L+s+(j+(n+1)))*a (j+(n+1))) =
        -(lens L (L+s+n)*a n) by linarith,abs_neg,abs_mul,
        abs_of_pos (light L (L+s) n).1,mul_assoc] at e
      exact (mul_le_mul_iff_right₀ (light L (L+s) n).1).mp e
    have lim : Tendsto x atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have u := ge_of_tendsto' (lim.mul_const (25/24*4)) bound
    simpa using u

theorem observable (L : ℕ) {a c : Bank} (ha : bounded a) (hc : bounded c)
    {T : ℝ} (ht : 0 < T)
    (same : ∀ t ∈ Set.Ioo 0 T, read L 0 (evolve 0 a t) = read L 0 (evolve 0 c t)) : a = c := by
  let t := T/2
  have u : t ∈ Set.Ioo 0 T := by unfold t; constructor <;> linarith
  have val {b : Bank} (hb : bounded b) (i : ℕ) : |evolve 0 b t i| ≤ 2 := by
    simpa using controlled (b:=0) (by norm_num) hb u.1.le i
  have h : evolve 0 a t = evolve 0 c t := by
    funext i
    apply sub_eq_zero.mp
    apply separates L (a:=fun j => evolve 0 a t j-evolve 0 c t j) _ _ i
    · intro j; exact (abs_sub _ _).trans (by linarith [val ha j,val hc j])
    intro r
    have d := (sums L r (a:=evolve 0 a t) (fun j => by linarith [val ha j])).sub
      (sums L r (a:=evolve 0 c t) (fun j => by linarith [val hc j]))
    rw [shifts L ha hc same r t u,sub_self] at d
    simpa [read,mul_sub] using d.tsum_eq
  exact (reset 0 a t).symm.trans ((congrArg (fun b => evolve 0 b (-t)) h).trans (reset 0 c t))

theorem closeRead (L : ℕ) {a : Bank} (ha : ∀ j, |a j| ≤ 2) :
    |moment a 0 - read L 0 a| ≤ x (L+1)*(25/24*2) := by
  have g : HasSum (fun j => x j*a j) (moment a 0) := by
    have h : Summable (fun j => x j*a j) := by
      apply Summable.of_norm
      apply (total.summable.mul_right 2).of_nonneg_of_le (fun _ => norm_nonneg _)
      intro j
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (positive _)]
      exact mul_le_mul_of_nonneg_left (ha _) (positive _).le
    have e (j : ℕ) : w j ^ 2 = x j := by
      unfold w x; rw [← pow_mul,mul_comm j 2,pow_mul]; norm_num
    simpa only [moment,e,zero_add,pow_one] using h.hasSum
  have h := g.sub (sums L 0 (a:=a) (fun j => by linarith [ha j]))
  simp only [Nat.zero_add,← sub_mul] at h
  have r := (h.summable.sum_add_tsum_nat_add (L+1)).trans h.tsum_eq
  rw [Finset.sum_eq_zero (fun j hj => by
    rw [leading L j (Nat.le_of_lt_succ (mem_range.mp hj)),sub_self,zero_mul]),zero_add] at r
  have q := (summable_nat_add_iff (f:=fun j => (x j-lens L j)*a j) (L+1)).mpr h.summable
  rw [← r,← Real.norm_eq_abs]
  apply q.hasSum.norm_le_of_bounded ((total.mul_right 2).mul_left (x (L+1)))
  intro j
  have e := light L 0 (j+(L+1))
  rw [Nat.zero_add] at e
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sub_nonneg.mpr e.2),← mul_assoc,
    show x (L+1)*x j = x (j+(L+1)) by unfold x; rw [← pow_add,Nat.add_comm (L+1) j]]
  exact mul_le_mul (sub_le_self _ e.1.le) (ha _) (abs_nonneg _) (positive _).le

theorem uniform {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L in atTop, ∀ a, bounded a → ∀ t : ℝ, 0 ≤ t →
      |moment (evolve 0 a t) 0 - read L 0 (evolve 0 a t)| < ε := by
  have lim : Tendsto x atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have small := ((lim.comp (tendsto_add_atTop_nat 1)).mul_const (25/24*2))
  rw [zero_mul] at small
  filter_upwards [small.eventually (gt_mem_nhds he)] with L h
  intro a ha t ht
  exact lt_of_le_of_lt (closeRead L (fun j => by
    simpa using controlled (b:=0) (by norm_num) ha ht j)) h

end DeepThought.MomentLens
