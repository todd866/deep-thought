import Mathlib
noncomputable section
namespace DeepThought.MomentRecord
variable {X : Type} [MetricSpace X]

-- A signed reading with unit sensitivity, tested only at specified samples.
def Writes (x : ℕ → X) (N : ℕ) (r : ℝ) :=
  ∃ f : X → ℝ, (∀ a b, |f a - f b| ≤ dist a b) ∧ f (x 0) ≤ -r ∧
    ∀ k, 0 < k → k ≤ N → r ≤ f (x k)

theorem criterion (x : ℕ → X) (N : ℕ) (r : ℝ) :
    Writes x N r ↔ ∀ k, 0 < k → k ≤ N → 2*r ≤ dist (x 0) (x k) := by
  constructor
  · rintro ⟨f,h,a,b⟩ k hk kn
    linarith [b k hk kn, (neg_le_abs (f (x 0)-f (x k))).trans (h (x 0) (x k))]
  · intro h
    refine ⟨fun y => dist (x 0) y - r, fun a b => ?_, by simp, fun k hk kn => ?_⟩
    · rw [sub_sub_sub_cancel_right,dist_comm (x 0) a,dist_comm (x 0) b]
      exact abs_dist_sub_le a b (x 0)
    · linarith [h k hk kn]

-- One sensor suffices simultaneously at every horizon.
theorem permanent (x : ℕ → X) (r : ℝ) :
    (∀ N, Writes x N r) ↔
    ∃ f : X → ℝ, (∀ a b, |f a - f b| ≤ dist a b) ∧ f (x 0) ≤ -r ∧
      ∀ k, 0 < k → r ≤ f (x k) := by
  constructor
  · intro h
    refine ⟨fun y => dist (x 0) y - r, fun a b => ?_, by simp, fun k hk => ?_⟩
    · rw [sub_sub_sub_cancel_right,dist_comm (x 0) a,dist_comm (x 0) b]
      exact abs_dist_sub_le a b (x 0)
    · linarith [(criterion x k r).mp (h k) k hk le_rfl]
  · rintro ⟨f,h,a,b⟩ N
    exact ⟨f,h,a,fun k hk _ => b k hk⟩

def Rewind (x : ℕ → X) (L : ℝ) :=
  ∀ i k, dist (x 0) (x k) ≤ L * dist (x i) (x (i+k))

theorem isometric {F : X → X} (h : Isometry F) (z : X) :
    Rewind (fun i => F^[i] z) 1 := by
  intro i k
  simp only [Function.iterate_zero_apply,Function.iterate_add_apply,one_mul]
  have eq (a b : X) : dist (F^[i] a) (F^[i] b) = dist a b := by
    clear k
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',h.dist_eq,ih]
  rw [eq]

theorem spacing {x : ℕ → X} {L r : ℝ} {N : ℕ} (rev : Rewind x L) (h : Writes x N r)
    {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) (ne : i ≠ j) :
    2*r ≤ L * dist (x i) (x j) := by
  wlog lt : i < j generalizing i j
  · rw [dist_comm]
    exact this hj hi ne.symm (by omega)
  have a := rev i (j-i)
  rw [Nat.add_sub_of_le lt.le] at a
  exact ((criterion x N r).mp h (j-i) (by omega) (by omega)).trans a

theorem capacity {x : ℕ → X} {L r : ℝ} {N : ℕ} (rev : Rewind x L) (h : Writes x N r)
    {A : Type} [Fintype A] (code : X → A)
    (small : ∀ u v, code u = code v → L * dist u v < 2*r) :
    N+1 ≤ Fintype.card A := by
  have inj : Function.Injective (fun i : Fin (N+1) => code (x i.val)) := by
    intro i j e
    by_contra ne
    exact (spacing rev h (by omega : i.val ≤ N) (by omega : j.val ≤ N)
      (fun q => ne (Fin.ext q))).not_gt (small _ _ e)
  simpa using Fintype.card_le_of_injective _ inj

theorem finiteHorizon [CompactSpace X] {x : ℕ → X} {L r : ℝ}
    (hl : 0 < L) (hr : 0 < r) (rev : Rewind x L) : ∃ N, ¬ Writes x N r := by
  obtain ⟨s,cover⟩ := (isCompact_univ : IsCompact (Set.univ : Set X)).elim_finite_subcover
    (fun y : X => Metric.ball y (r/L)) (fun _ => Metric.isOpen_ball)
    (fun y _ => Set.mem_iUnion.mpr ⟨y,Metric.mem_ball_self (by positivity)⟩)
  have pick (y : X) : ∃ i : s, dist y i.val < r/L := by
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (cover (Set.mem_univ y))
    obtain ⟨his,hy⟩ := Set.mem_iUnion.mp hi
    exact ⟨⟨i,his⟩,hy⟩
  choose code hc using pick
  refine ⟨Fintype.card s,fun h => ?_⟩
  have bound := capacity rev h code (by
    intro u v e
    have a := (lt_div_iff₀ hl).mp (hc u)
    have b := (lt_div_iff₀ hl).mp (hc v)
    rw [e] at a
    have t := mul_le_mul_of_nonneg_left (dist_triangle_right u v (code v).val) hl.le
    linarith)
  omega


abbrev Interval := Set.Icc (0:ℝ) 1

def square : Interval ≃ₜ Interval where
  toFun x := ⟨x.val^2,sq_nonneg _,pow_le_one₀ x.property.1 x.property.2⟩
  invFun x := ⟨Real.sqrt x.val,Real.sqrt_nonneg _,Real.sqrt_le_one.mpr x.property.2⟩
  left_inv x := Subtype.ext (Real.sqrt_sq x.property.1)
  right_inv x := Subtype.ext (Real.sq_sqrt x.property.1)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def path (n : ℕ) : Interval := square^[n] ⟨1/2,by norm_num⟩

theorem drops (n : ℕ) : (path (n+1)).val ≤ 1/4 := by
  induction n with
  | zero => change ((1:ℝ)/2)^2 ≤ 1/4; norm_num
  | succ n ih =>
    have e : path (n+1+1) = square (path (n+1)) := Function.iterate_succ_apply' _ _ _
    rw [e]
    change (path (n+1)).val ^ 2 ≤ 1/4
    nlinarith [(path (n+1)).property.1]

theorem sharpMargin (r : ℝ) : (∀ N, Writes path N r) ↔ r ≤ 1/8 := by
  constructor
  · intro h
    have e := (criterion path 1 r).mp (h 1) 1 (by decide) le_rfl
    change 2*r ≤ dist ((1:ℝ)/2) ((1/2)^2) at e
    norm_num [Real.dist_eq] at e
    linarith
  · intro h N
    apply (criterion path N r).mpr
    rintro (_|k) hk _
    · omega
    change 2*r ≤ dist ((1:ℝ)/2) (path (k+1)).val
    rw [Real.dist_eq]
    exact le_trans (by linarith [drops k]) (le_abs_self _)

theorem unstableInverse {L : ℝ} (hl : 0 < L) : ¬ Rewind path L := by
  intro h
  obtain ⟨n,hn⟩ := finiteHorizon hl (by norm_num : (0:ℝ) < 1/8) h
  exact hn ((sharpMargin _).mpr le_rfl n)


theorem closedForm (n : ℕ) : (path n).val = 1 / (2:ℝ)^(2^n : ℕ) := by
  induction n with
  | zero => change (1:ℝ)/2 = _; norm_num
  | succ n ih =>
    have e : path (n+1) = square (path n) := Function.iterate_succ_apply' _ _ _
    rw [e]
    change (path n).val ^ 2 = _
    rw [ih,pow_succ (2:ℕ) n,pow_mul,div_pow,one_pow]

theorem inverseCost (i : ℕ) {L : ℝ} (hl : 0 ≤ L)
    (h : dist (path 0) (path 1) ≤ L * dist (path i) (path (i+1))) :
    (2:ℝ)^(2^i : ℕ) / 4 ≤ L := by
  have d : dist (path i) (path (i+1)) ≤ (path i).val := by
    change dist (path i).val (path (i+1)).val ≤ _
    rw [Real.dist_eq]
    have e : path (i+1) = square (path i) := Function.iterate_succ_apply' _ _ _
    rw [e]
    change |(path i).val - (path i).val^2| ≤ _
    have a := (path i).property.1
    have b := (path i).property.2
    rw [abs_le]
    constructor <;> nlinarith
  have q := h.trans (mul_le_mul_of_nonneg_left d hl)
  rw [closedForm,mul_one_div] at q
  change dist ((1:ℝ)/2) ((1/2)^2) ≤ _ at q
  norm_num [Real.dist_eq] at q
  have e := (le_div_iff₀ (by positivity)).mp q
  linarith

end DeepThought.MomentRecord
