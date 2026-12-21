import PhaseTravel
namespace DeepThought.SlipSpacing
open HarmonicGrid BoundaryPhase PhaseTravel
noncomputable section

/-- Unwrapped turns measured from the initial state. -/
structure Motion where
  f : ℕ → ContinuousMap unitInterval ℝ
  start : ∀ i, f i 0 = 0
  finish : ∀ i, (↑(f i 1) : HarmonicGrid.C) = ↑(offset i)

def Travel (p : Motion) (i : ℕ) := p.f i 1
def winding (p : Motion) (i : ℕ) := Travel p i - 2 * Travel p (i+1)
def record (p : Motion) (i : ℕ) (t : unitInterval) : HarmonicGrid.C :=
  ↑(p.f i t - 2*p.f (i+1) t)
def Slips (p : Motion) (i : ℕ) := ∃ t, ‖record p i t‖ = 1/2

theorem lift_any (x : Stream) (q : Path x (target x)) :
    ∃ p : Motion, ∀ i t, record p i t = edge (q t) i - edge x i := by
  have cov : IsCoveringMap (fun t : ℝ => (↑t : HarmonicGrid.C)) :=
    (AddCircle.isAddQuotientCoveringMap_coe (1:ℝ)).isCoveringMap _ _
  let f (i : ℕ) : ContinuousMap unitInterval HarmonicGrid.C :=
    ⟨fun t => q t i - x i, ((continuous_apply i).comp q.continuous).sub continuous_const⟩
  have e (i) : f i 0 = (↑(0:ℝ) : HarmonicGrid.C) := by simp [f]
  let g (i) := cov.liftPath (f i) 0 (e i)
  have he (i) (t : unitInterval) : (↑(g i t) : HarmonicGrid.C) = q t i - x i :=
    congrFun (cov.liftPath_lifts (f i) 0 (e i)) t
  have fin (i) : (↑(g i 1) : HarmonicGrid.C) = ↑(offset i) := by
    rw [he,q.target,target,add_sub_cancel_left]
  refine ⟨⟨g,fun i => cov.liftPath_zero _ _ _,fin⟩,?_⟩
  intro i t
  change (↑(g i t - 2*g (i+1) t) : HarmonicGrid.C) = _
  rw [AddCircle.coe_sub,show 2*g (i+1) t = (2:ℕ) • g (i+1) t by simp [nsmul_eq_mul],
    AddCircle.coe_nsmul,he,he,smul_sub]
  unfold edge
  abel

private theorem link (i : ℕ) :
    (↑(offset i) : HarmonicGrid.C) = (2:ℕ) • (↑(offset (i+1)) : HarmonicGrid.C) := by
  have h := congrFun (same 0) i
  simpa [edge,target,sub_eq_zero] using h

theorem integer_turn (p : Motion) (i : ℕ) : ∃ k : ℤ, (k:ℝ) = winding p i := by
  have eq : (↑(winding p i) : HarmonicGrid.C) = 0 := by
    unfold winding Travel
    rw [AddCircle.coe_sub,show 2*p.f (i+1) 1 = (2:ℕ) • p.f (i+1) 1 by simp [nsmul_eq_mul],
      AddCircle.coe_nsmul,p.finish,p.finish,link i,sub_self]
  simpa [zsmul_eq_mul] using (AddCircle.coe_eq_zero_iff _).mp eq

theorem crossing (p : Motion) (i : ℕ) (ne : winding p i ≠ 0) : Slips p i := by
  obtain ⟨k,hk⟩ := integer_turn p i
  have kn : k ≠ 0 := by intro e; apply ne; rw [← hk,e]; simp
  have big : (1:ℝ) ≤ |winding p i| := by rw [← hk]; exact_mod_cast Int.one_le_abs kn
  let f (t : unitInterval) := |p.f i t - 2*p.f (i+1) t|
  have c : Continuous f := ((p.f i).continuous.sub
    (continuous_const.mul (p.f (i+1)).continuous)).abs
  have a : f 0 = 0 := by simp [f,p.start]
  have b : 1 ≤ f 1 := big
  obtain ⟨t,ht⟩ := intermediate_value_univ 0 1 c (show (1:ℝ)/2 ∈ Set.Icc (f 0) (f 1)
    from ⟨by linarith,by linarith⟩)
  refine ⟨t,?_⟩
  unfold record
  unfold f at ht
  rw [(AddCircle.norm_coe_eq_abs_iff 1 (by norm_num)).mpr (by rw [ht,abs_one]),ht]

theorem minimum (p : Motion) (i : ℕ) : 1/3 ≤ |Travel p i| := by
  by_contra! lt
  have h := congrArg norm (p.finish i)
  change ‖(↑(Travel p i) : HarmonicGrid.C)‖ = _ at h
  rw [(AddCircle.norm_coe_eq_abs_iff 1 (by norm_num)).mpr (by rw [abs_one]; linarith),
    (AddCircle.norm_coe_eq_abs_iff 1 (by norm_num)).mpr (by rw [abs_one,size]; norm_num),
    size] at h
  exact lt.ne h

theorem quiet_cost (p : Motion) (i n : ℕ)
    (q : ∀ j, i ≤ j → j < i+n → winding p j = 0) :
    2^n/3 ≤ |Travel p i| := by
  induction n generalizing i with
  | zero => simpa using minimum p i
  | succ n ih =>
    have b := ih (i+1) (fun j l u => q j (by omega) (by omega))
    have e := sub_eq_zero.mp (q i le_rfl (by omega))
    rw [e,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),pow_succ]
    linarith

theorem forced (p : Motion) (i n : ℕ) (bound : |Travel p i| < 2^n/3) :
    ∃ j, i ≤ j ∧ j < i+n ∧ winding p j ≠ 0 ∧ Slips p j := by
  by_contra! no
  exact bound.not_ge (quiet_cost p i n (fun j l u => by
    by_contra ne
    exact no j l u ne (crossing p j ne)))

theorem turns_bound (p : Motion) (i : ℕ) :
    1 + 3 * (|Travel p (i+1)| - |Travel p i|) ≤ 2 * |winding p i| := by
  have h : 2 * |Travel p (i+1)| ≤ |Travel p i| + |winding p i| := by
    have a := abs_sub (Travel p i) (winding p i)
    rw [show Travel p i - winding p i = 2*Travel p (i+1) by unfold winding; abel,
      abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at a
    exact a
  by_cases zero : winding p i = 0
  · rw [zero,abs_zero] at h ⊢
    linarith [minimum p (i+1)]
  · obtain ⟨k,e⟩ := integer_turn p i
    have kn : k ≠ 0 := by intro z; apply zero; rw [← e,z]; simp
    have b : (1:ℝ) ≤ |winding p i| := by rw [← e]; exact_mod_cast Int.one_le_abs kn
    linarith [minimum p i]

theorem total (p : Motion) (n : ℕ) :
    (n:ℝ) + 3*(|Travel p n| - |Travel p 0|) ≤
      2 * ∑ i ∈ Finset.range n, |winding p i| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Nat.cast_succ]
    linarith [turns_bound p n]

def span (n i : ℕ) := n - i % (n+1)
def turns (n i : ℕ) : ℝ := 2^(span n i)*offset (i+span n i)

private theorem phase (i k : ℕ) :
    (↑((2:ℝ)^k * offset (i+k)) : HarmonicGrid.C) = ↑(offset i) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_assoc,show i+(k+1) = i+1+k by omega,
      show ∀ a : ℝ, 2*a = (2:ℕ) • a by intro; simp [nsmul_eq_mul],
      AddCircle.coe_nsmul,ih,← link]

def periodic (n : ℕ) : Motion where
  f i := ⟨fun t => t.val * turns n i,continuous_subtype_val.mul continuous_const⟩
  start i := by change (0:ℝ)*turns n i = 0; rw [zero_mul]
  finish i := by
    change (↑((1:ℝ)*turns n i) : HarmonicGrid.C) = _
    rw [one_mul]; exact phase i (span n i)

theorem amplitude (n i : ℕ) : |Travel (periodic n) i| = 2^(span n i)/3 := by
  change |(1:ℝ)*turns n i| = _
  rw [one_mul,turns]
  rw [abs_mul,size,abs_of_pos (by positivity : (0:ℝ)<2^(span n i))]
  ring

theorem bounded (n i : ℕ) : |Travel (periodic n) i| ≤ 2^n/3 := by
  rw [amplitude]
  exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))
    (by norm_num)

private theorem between {i n : ℕ} (h : i % (n+1) ≠ n) :
    turns n i = 2 * turns n (i+1) := by
  have r := Nat.mod_lt i (by omega : 0 < n+1)
  have e : span n i = span n (i+1)+1 := by
    unfold span
    rw [Nat.add_mod i 1,Nat.mod_eq_of_lt (by omega : 1 < n+1),
      Nat.mod_eq_of_lt (by omega : i%(n+1)+1 < n+1)]
    omega
  unfold turns
  rw [e,pow_succ',mul_assoc,show i+(span n (i+1)+1) = i+1+span n (i+1) by omega]

theorem spacing (n i : ℕ) : Slips (periodic n) i ↔ i % (n+1) = n := by
  constructor
  · rintro ⟨t,h⟩
    by_contra no
    have e : (t:ℝ)*turns n i - 2*((t:ℝ)*turns n (i+1)) = 0 := by
      rw [between no]; ring
    change ‖(↑((t:ℝ)*turns n i - 2*((t:ℝ)*turns n (i+1))) : HarmonicGrid.C)‖ = 1/2 at h
    rw [e] at h
    norm_num at h
  · intro h
    apply crossing
    intro eq
    have a := amplitude n i
    rw [show span n i = 0 by simp [span,h],pow_zero,sub_eq_zero.mp eq,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ)<2)] at a
    linarith [minimum (periodic n) (i+1)]

theorem two_step (i : ℕ) :
    |winding (periodic 1) (2*i)| = 0 ∧ |winding (periodic 1) (2*i+1)| = 1 := by
  have val (j) : Travel (periodic 1) j = turns 1 j := by
    change (1:ℝ)*turns 1 j = _; rw [one_mul]
  have a : turns 1 (2*i) = 2*turns 1 (2*i+1) := between (by omega)
  have b : span 1 (2*i+1) = 0 := by unfold span; omega
  have c : span 1 (2*i+1+1) = 1 := by unfold span; omega
  simp only [winding,val,a,sub_self,abs_zero,true_and]
  unfold turns
  rw [b,c,Nat.add_zero,show offset (2*i+1+1+1) = offset (2*i+1) by rw [offset,offset,neg_neg]]
  rw [show (2:ℝ)^0*offset (2*i+1) - 2*(2^1*offset (2*i+1)) =
    -3*offset (2*i+1) by ring,abs_mul,size]
  norm_num

theorem attain (n : ℕ) :
    ∑ i ∈ Finset.range (2*n), |winding (periodic 1) i| = (n:ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,Finset.sum_range_succ,Finset.sum_range_succ,ih,
      (two_step n).1,(two_step n).2]
    simp

theorem realise (p : Motion) (x : Stream) :
    ∃ q : Path x (target x), ∀ i t, record p i t = edge (q t) i - edge x i := by
  have cov : IsCoveringMap (fun t : ℝ => (↑t : HarmonicGrid.C)) :=
    (AddCircle.isAddQuotientCoveringMap_coe (1:ℝ)).isCoveringMap _ _
  let q : Path x (target x) := {
    toFun := fun t i => x i + ↑(p.f i t)
    continuous_toFun := continuous_pi fun i =>
      continuous_const.add (cov.continuous.comp (p.f i).continuous)
    source' := by funext i; simp [p.start]
    target' := by funext i; rw [p.finish]; rfl }
  refine ⟨q,?_⟩
  intro i t
  change _ = (x i + ↑(p.f i t) - (2:ℕ) • (x (i+1) + ↑(p.f (i+1) t))) - _
  unfold record edge
  rw [AddCircle.coe_sub,show 2*p.f (i+1) t = (2:ℕ) • p.f (i+1) t by simp [nsmul_eq_mul],
    AddCircle.coe_nsmul,smul_add]
  abel

theorem asymptotic (p : Motion) (q : ℝ) (lt : q < 1/2) :
    ∃ N : ℕ, ∀ n ≥ N, q * (n:ℝ) < ∑ i ∈ Finset.range n, |winding p i| := by
  have pos : 0 < 1-2*q := by linarith
  obtain ⟨N,h⟩ := exists_nat_gt (3*|Travel p 0|/(1-2*q))
  refine ⟨N,fun n hn => ?_⟩
  have l := (div_lt_iff₀ pos).mp (h.trans_le (by exact_mod_cast hn : (N:ℝ) ≤ n))
  nlinarith [total p n,minimum p n]

end
end DeepThought.SlipSpacing
