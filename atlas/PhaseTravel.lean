import BoundaryPhase
namespace DeepThought.PhaseTravel
open HarmonicGrid BoundaryPhase Filter Topology
noncomputable section

def slide (x : Stream) (s : ℝ) : Stream := fun i => x i + ↑(s / (2:ℝ)^i)
def compatible (x : Stream) := {y : Stream | edge y = edge x}

private theorem cover : IsCoveringMap (fun t : ℝ => (↑t : HarmonicGrid.C)) :=
  (AddCircle.isAddQuotientCoveringMap_coe (1:ℝ)).isCoveringMap _ _

theorem slide_cont (x : Stream) : Continuous (slide x) := by
  apply continuous_pi
  intro i
  exact continuous_const.add (cover.continuous.comp (continuous_id.div_const _))

theorem preserve (x : Stream) (s : ℝ) : edge (slide x s) = edge x := by
  funext i
  simp only [edge,slide,smul_add,← AddCircle.coe_nsmul,nsmul_eq_mul,Nat.cast_ofNat]
  rw [show 2*(s/(2:ℝ)^(i+1)) = s/2^i by rw [pow_succ]; field_simp]
  abel

theorem match_down (x y : Stream) (eq : edge y = edge x) (n : ℕ) (s : ℝ)
    (endpt : slide x s n = y n) : ∀ i ≤ n, slide x s i = y i := by
  intro i hi
  induction hi using Nat.decreasingInduction with
  | self => exact endpt
  | of_succ i _ ih =>
    have g := congrFun ((preserve x s).trans eq.symm) i
    unfold edge at g
    rw [ih] at g
    rw [sub_eq_add_neg,sub_eq_add_neg] at g
    exact add_right_cancel g

theorem match_prefix (x y : Stream) (eq : edge y = edge x) (n : ℕ) :
    ∃ s : ℝ, |s| ≤ 2^n/2 ∧ ∀ i ≤ n, slide x s i = y i := by
  obtain ⟨t,ht⟩ := QuotientAddGroup.mk_surjective (y n - x n)
  change (↑t : HarmonicGrid.C) = _ at ht
  refine ⟨(t-round t)*2^n,?_,match_down x y eq n _ ?_⟩
  · rw [abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^n)]
    nlinarith [mul_le_mul_of_nonneg_right (abs_sub_round t) (by positivity : (0:ℝ) ≤ 2^n)]
  · have z : (↑((round t):ℝ) : HarmonicGrid.C) = 0 :=
      (AddCircle.coe_eq_zero_iff _).mpr ⟨round t,by simp⟩
    unfold slide
    rw [mul_div_cancel_right₀ _ (by positivity),AddCircle.coe_sub,z,sub_zero,ht,add_sub_cancel]

theorem connected (x : Stream) : IsConnected (compatible x) := by
  have c : Continuous edge := by
    apply continuous_pi
    intro i
    simp only [edge,two_smul]
    fun_prop
  have closed : IsClosed (compatible x) := isClosed_eq c continuous_const
  have eq : closure (Set.range (slide x)) = compatible x := by
    apply Set.Subset.antisymm
    · apply closure_minimal _ closed
      rintro _ ⟨s,rfl⟩
      exact preserve x s
    · intro y hy
      choose s _ h using match_prefix x y hy
      have lim : Tendsto (fun n => slide x (s n)) atTop (𝓝 y) := by
        rw [tendsto_pi_nhds]
        intro i
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_ge_atTop i] with n hn
        exact (h n i hn).symm
      exact mem_closure_of_tendsto lim (Eventually.of_forall fun n => ⟨s n,rfl⟩)
  rw [← eq]
  exact (isConnected_range (slide_cont x)).closure

theorem lift {x y : Stream} (p : Path x y) (obs : ∀ t, edge (p t) = edge x) :
    ∃ g : ContinuousMap unitInterval ℝ, g 0 = 0 ∧ ∀ t, p t = slide x (g t) := by
  let f (i : ℕ) : ContinuousMap unitInterval HarmonicGrid.C :=
    ⟨fun t => p t i - x i, ((continuous_apply i).comp p.continuous).sub continuous_const⟩
  have e (i) : f i 0 = (↑(0:ℝ) : HarmonicGrid.C) := by simp [f]
  let g (i) := cover.liftPath (f i) 0 (e i)
  have hz (i) : g i 0 = 0 := cover.liftPath_zero _ _ _
  have he (i) (t : unitInterval) : (↑(g i t) : HarmonicGrid.C) = p t i - x i :=
    congrFun (cover.liftPath_lifts (f i) 0 (e i)) t
  have step (i) : (g i : unitInterval → ℝ) = fun t => 2*g (i+1) t := by
    apply cover.eq_of_comp_eq (g i).continuous
      (continuous_const.mul (g (i+1)).continuous) _ 0 (by simp [hz])
    funext t
    change (↑(g i t) : HarmonicGrid.C) = ↑(2*g (i+1) t)
    rw [he,show 2*g (i+1) t = (2:ℕ) • g (i+1) t by simp [nsmul_eq_mul],
      AddCircle.coe_nsmul,he,smul_sub]
    have h := congrFun (obs t) i
    unfold edge at h
    rw [sub_eq_sub_iff_add_eq_add] at h ⊢
    exact h.trans (add_comm _ _)
  refine ⟨g 0,hz 0,fun t => ?_⟩
  funext i
  have a : g 0 t / 2^i = g i t := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ,← div_div,ih,congrFun (step i) t]
      ring
  unfold slide
  rw [a,he,add_sub_cancel]

def offset : ℕ → ℝ
  | 0 => 1/3
  | n+1 => -offset n

def target (x : Stream) : Stream := fun i => x i + ↑(offset i)

theorem size (i : ℕ) : |offset i| = 1/3 := by
  induction i with
  | zero => norm_num [offset]
  | succ i ih => rwa [offset,abs_neg]

theorem same (x : Stream) : edge (target x) = edge x := by
  have law (i : ℕ) : (2:ℕ) • (↑(offset (i+1)) : HarmonicGrid.C) = ↑(offset i) := by
    induction i with
    | zero =>
      rw [← AddCircle.coe_nsmul,← sub_eq_zero,← AddCircle.coe_sub]
      exact (AddCircle.coe_eq_zero_iff _).mpr ⟨-1,by norm_num [offset,nsmul_eq_mul]⟩
    | succ i ih =>
      rw [offset,AddCircle.coe_neg,smul_neg,ih]
      rw [offset,AddCircle.coe_neg]
  funext i
  simp only [edge,target,smul_add,law]
  abel

theorem exact_cost (x : Stream) (n : ℕ) :
    IsLeast (Set.image (fun s : ℝ => |s|) {s | ∀ i ≤ n, slide x s i = target x i})
      (2^n/3) := by
  constructor
  · refine ⟨offset n * 2^n,match_down x _ (same x) n _ ?_,?_⟩
    · unfold slide target
      rw [mul_div_cancel_right₀ _ (by positivity)]
    · dsimp only
      rw [abs_mul,size,abs_of_pos (by positivity : (0:ℝ)<2^n)]
      ring
  · rintro _ ⟨s,h,rfl⟩
    have e := add_left_cancel (h n le_rfl : x n + (↑(s/2^n) : HarmonicGrid.C) =
      x n + ↑(offset n))
    by_contra! bad
    have a : |s/2^n| < 1/3 := by
      rw [abs_div,abs_of_pos (by positivity : (0:ℝ)<2^n),div_lt_iff₀ (by positivity)]
      linarith
    have norm := congrArg norm e
    rw [(AddCircle.norm_coe_eq_abs_iff 1 (by norm_num)).mpr (by rw [abs_one]; linarith),
      (AddCircle.norm_coe_eq_abs_iff 1 (by norm_num)).mpr (by rw [abs_one,size]; norm_num),
      size] at norm
    exact a.ne norm

theorem unreachable (x : Stream) :
    ¬ ∃ p : Path x (target x), ∀ t, edge (p t) = edge x := by
  rintro ⟨p,obs⟩
  obtain ⟨g,_,h⟩ := lift p obs
  have eq := (h 1).symm.trans p.target
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (3*|g 1|) (by norm_num : (1:ℝ)<2)
  have lb := (exact_cost x n).2 (show |g 1| ∈ _ from
    ⟨g 1,fun i _ => congrFun eq i,rfl⟩)
  linarith

theorem accessible (x : Stream) (s : ℝ) :
    ∃ p : Path x (slide x s), ∀ t, edge (p t) = edge x := by
  let p : Path x (slide x s) :=
    { toFun := fun t => slide x (t.val * s)
      continuous_toFun := (slide_cont x).comp (continuous_subtype_val.mul continuous_const)
      source' := by funext i; simp [slide]
      target' := by simp }
  exact ⟨p,fun t => preserve x _⟩

theorem finite_test (x y : Stream) (eq : edge y = edge x) (n : ℕ) :
    ∃ z : Stream, (∀ i ≤ n, z i = y i) ∧ ∃ p : Path x z, ∀ t, edge (p t) = edge x := by
  obtain ⟨s,_,h⟩ := match_prefix x y eq n
  exact ⟨slide x s,h,accessible x s⟩

theorem invisible {A : Type} [TopologicalSpace A] [T2Space A] (f : Stream → A)
    (cont : Continuous f) (x : Stream)
    (fixed : ∀ z, (∃ p : Path x z, ∀ t, edge (p t) = edge x) → f z = f x)
    (y : Stream) (eq : edge y = edge x) : f y = f x := by
  choose z agree reach using finite_test x y eq
  have lim : Tendsto z atTop (𝓝 y) := by
    rw [tendsto_pi_nhds]
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop i] with n hn
    exact (agree n i hn).symm
  apply tendsto_nhds_unique ((cont.tendsto y).comp lim)
  exact tendsto_const_nhds.congr' (Eventually.of_forall fun n => (fixed (z n) (reach n)).symm)

private theorem antipodal (z : HarmonicGrid.C) (kill : (2:ℕ) • z = 0) (ne : z ≠ 0) :
    ‖z‖ = 1/2 := by
  let t := (AddCircle.equivIco (1:ℝ) 0 z).val
  have lo : 0 ≤ t := (AddCircle.equivIco (1:ℝ) 0 z).property.1
  have hi : t < 1 := by simpa [t] using (AddCircle.equivIco (1:ℝ) 0 z).property.2
  have eq : (↑t : HarmonicGrid.C) = z := AddCircle.coe_equivIco
  have pos : 0 < t := lt_of_le_of_ne lo (by
    intro e
    apply ne
    rw [← eq,← e]
    simp)
  rw [← eq,← AddCircle.coe_nsmul,nsmul_eq_mul] at kill
  obtain ⟨m,h⟩ := (AddCircle.coe_eq_zero_iff _).mp kill
  rw [zsmul_eq_mul,mul_one] at h
  push_cast at h
  have ml : (0:ℤ) < m := by exact_mod_cast (show (0:ℝ) < m by linarith)
  have mh : m < 2 := by exact_mod_cast (show (m:ℝ) < 2 by linarith)
  rw [show m = 1 by omega,Int.cast_one] at h
  rw [← eq,show t = 1/2 by linarith,
    (AddCircle.norm_coe_eq_abs_iff 1 (by norm_num)).mpr (by norm_num)]
  norm_num

theorem next_error (x : Stream) (n : ℕ) (s : ℝ)
    (hit : ∀ i ≤ n, slide x s i = target x i) (budget : |s| < 2^(n+1)/3) :
    ‖slide x s (n+1)-target x (n+1)‖ = 1/2 := by
  apply antipodal
  · have h := congrFun ((preserve x s).trans (same x).symm) n
    unfold edge at h
    rw [hit n le_rfl] at h
    rw [smul_sub,sub_eq_zero]
    exact neg_injective (add_left_cancel (by simpa only [sub_eq_add_neg] using h :
      target x n + -((2:ℕ) • slide x s (n+1)) = target x n + -((2:ℕ) • target x (n+1))))
  · intro zero
    have m := match_down x _ (same x) (n+1) s (sub_eq_zero.mp zero)
    exact budget.not_ge ((exact_cost x (n+1)).2 ⟨s,m,rfl⟩)

end
end DeepThought.PhaseTravel
