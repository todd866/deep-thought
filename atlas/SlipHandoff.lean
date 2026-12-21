import SlipSpread
namespace DeepThought.SlipHandoff
open Finset SlipSwitch SlipGate SlipSignal SlipHelpers SlipSpread
open SlipLift (X base drag lift shift)
open SlipThreshold (wind evenW oddW)
noncomputable section
variable {n : ℕ} [NeZero n] {a b : ℝ}

private theorem changeBound (x y : ℝ) : err x ≤ |x-y| + err y := by
  refine (round_le (wind x) (round (wind y))).trans ?_
  rw [show wind x - (round (wind y):ℝ) = -(x-y)+(wind y-round (wind y)) by unfold wind; ring]
  simpa only [err,abs_neg] using abs_add_le (-(x-y)) (wind y-(round (wind y):ℝ))

theorem continuous_err : Continuous err := by
  rw [Metric.continuous_iff]
  intro x ε he
  refine ⟨ε,he,?_⟩
  intro y hy
  rw [Real.dist_eq] at hy ⊢
  have t := changeBound x y
  rw [abs_sub_comm x y] at t
  exact abs_lt.mpr ⟨by linarith,by linarith [changeBound y x]⟩

def peakOf (u : Fin n → ℝ) := ‖fun j => err (u j)‖
private theorem peak_spec (u : Fin n → ℝ) :
    ∃ i, err (u i) = peakOf u ∧ ∀ j, err (u j) ≤ peakOf u := by
  obtain ⟨i,hi⟩ := Finite.exists_max (fun j => err (u j))
  have eq (j : Fin n) : ‖err (u j)‖ = err (u j) := by simp [err]
  have up : peakOf u ≤ err (u i) := by
    apply (pi_norm_le_iff_of_nonneg (show 0 ≤ err (u i) from abs_nonneg _)).mpr
    intro j; rw [eq]; exact hi j
  have low (j : Fin n) : err (u j) ≤ peakOf u := by
    rw [← eq j]; exact norm_le_pi_norm (fun k => err (u k)) j
  exact ⟨i,(low i).antisymm up,low⟩

private theorem half_le (x : ℝ) (h : wind x = 1/2) : err x = 1/2 := by
  unfold err
  rw [h]; norm_num [round_eq]

private theorem below (u : Fin n → ℝ) : peakOf u ≤ 1/2 := by
  obtain ⟨i,e,_⟩ := peak_spec u
  rw [← e]; exact abs_sub_round _

private theorem center_of_zero {x : X n} (e : peakOf x.1 = 0) (f : peakOf x.2 = 0) :
    ∃ u : State n, x = center u := by
  have g (v : Fin n → ℝ) (h : peakOf v = 0) (i : Fin n) :
      v i = shift (round (wind (v i))) := by
    obtain ⟨_,_,mx⟩ := peak_spec v
    have m : err (v i) = 0 := le_antisymm ((mx i).trans h.le) (abs_nonneg _)
    rw [err,abs_eq_zero] at m
    unfold shift
    unfold wind at *
    linarith
  refine ⟨(fun i => round (wind (x.1 i)),fun i => round (wind (x.2 i))),?_⟩
  exact Prod.ext (funext fun i => by simpa [center,lift] using g x.1 e i)
    (funext fun i => by simpa [center,lift] using g x.2 f i)

private theorem adjacent (ha : 0 ≤ a) (hb : a < 3*b) (u : State n)
    (cap : drag a b (center u) < base n a b + (b-a/3)/2) (i : Fin n) :
    u.1 i + u.2 i = 1 := by
  let J := 4*b/(b-a/3)
  have pos : 0 < b-a/3 := by linarith
  have hj : 4 ≤ J := (le_div_iff₀ pos).mpr (by linarith)
  have mul : (b-a/3)*J = 4*b := by unfold J; rw [mul_comm,div_mul_cancel₀ _ pos.ne']
  have w := whole a b J mul u
  unfold center at cap
  rw [SlipLift.scale,one_pow,one_mul] at cap
  unfold excess base at cap
  have c : cost J u < 1 := by
    apply lt_of_mul_lt_mul_left _ pos.le
    linarith only [w,cap]
  have d := single_le_sum (f:=fun j => L J (u.1 j) (u.2 j)+L J (u.1 (s j)) (u.2 j))
    (fun _ _ => add_nonneg (positive hj _ _) (positive hj _ _)) (mem_univ i)
  have small : L J (u.1 i) (u.2 i) < 1 := by
    unfold cost at c
    linarith [positive hj (u.1 (s i)) (u.2 i)]
  by_contra bad
  by_cases y : u.2 i = 0
  · by_cases x : u.1 i = 0
    · norm_num [x,y,L] at small
    have h := costly hj (u.2 i) _ x (Or.inr (show u.1 i ≠ 1 by omega))
    rw [show L J (u.2 i) (u.1 i) = L J (u.1 i) (u.2 i) by unfold L; ring] at h
    linarith
  have h := costly hj (u.1 i) _ y (by omega)
  linarith

def test (A B u v : ℝ) := max (min u v) (max (min (B-A) u) (min (A-B) v))
def witness (x : X n) := test (peakOf x.1) (peakOf x.2)
  (evenW x 0 - 1/2) (1/2 - oddW x 0)

private theorem side {A B u v : ℝ} (z : test A B u v = 0) :
    (A < B → u = 0) ∧ (B < A → v = 0) ∧ (u = v → u = 0) := by
  unfold test at z
  have bound := max_le_iff.mp z.le
  have more := max_le_iff.mp bound.2
  have one := le_max_iff.mp z.ge
  rw [le_max_iff] at one
  rcases one with h|h|h
  · obtain ⟨l,r⟩ := le_min_iff.mp h
    have either := min_le_iff.mp bound.1
    have m := min_le_iff.mp more.1
    have k := min_le_iff.mp more.2
    exact ⟨fun g => by linarith [m.resolve_left (by linarith)],
      fun g => by linarith [k.resolve_left (by linarith)],
      fun g => by rcases either with e|e <;> linarith⟩
  · obtain ⟨l,r⟩ := le_min_iff.mp h
    have m := min_le_iff.mp more.1
    exact ⟨fun g => by linarith [m.resolve_left (by linarith)],fun g => by linarith,
      fun g => by rcases min_le_iff.mp bound.1 with e|e <;> linarith⟩
  · obtain ⟨l,r⟩ := le_min_iff.mp h
    have m := min_le_iff.mp more.2
    exact ⟨fun g => by linarith,fun g => by linarith [m.resolve_left (by linarith)],
      fun g => by rcases min_le_iff.mp bound.1 with e|e <;> linarith⟩

private theorem witness_zero (ha : 0 ≤ a) (hb : a < 3*b) {x : X n}
    (cap : drag a b x < base n a b + (b-a/3)/2) (e : witness x = 0) :
    peakOf x.1 = peakOf x.2 ∧ 0 < peakOf x.1 := by
  unfold witness at e
  obtain ⟨l,r,same⟩ := side e
  have eq : peakOf x.1 = peakOf x.2 := by
    rcases lt_trichotomy (peakOf x.1) (peakOf x.2) with h|h|h
    · obtain ⟨_,_,g⟩ := peak_spec x.1
      have t := half_le (x.1 0) (sub_eq_zero.mp (l h))
      linarith [g 0,below x.2]
    · exact h
    · obtain ⟨_,_,g⟩ := peak_spec x.2
      have t := half_le (x.2 0) (sub_eq_zero.mp (r h)).symm
      linarith [g 0,below x.1]
  refine ⟨eq,?_⟩
  by_contra! le
  have z : peakOf x.1 = 0 := le.antisymm (norm_nonneg _)
  obtain ⟨u,rfl⟩ := center_of_zero z (eq.symm.trans z)
  have d := adjacent ha hb u cap 0
  have g : (u.1 0:ℝ)+u.2 0 = 1 := by exact_mod_cast d
  simp [center,lift,evenW,oddW,wind,shift] at same
  have bad : (u.1 0:ℝ) = 1/2 := by
    have t := same (by linarith)
    linarith
  have zz : 2*u.1 0 = 1 := by exact_mod_cast (show (2:ℝ)*u.1 0 = 1 by linarith)
  omega

theorem handoff (ha : 0 ≤ a) (hb : a < 3*b)
    (γ : Path (center (start n)) (center (finish n)))
    (budget : ∀ t, drag a b (γ t) < base n a b + (b-a/3)/2) :
    ∃ t i j, 0 < signal (γ t) (Sum.inl i) ∧
      signal (γ t) (Sum.inl i) = signal (γ t) (Sum.inr j) ∧
      ∀ k, signal (γ t) k ≤ signal (γ t) (Sum.inl i) := by
  have c : Continuous (fun t => witness (γ t)) := by
    unfold witness test peakOf evenW oddW wind
    have ce := continuous_err
    fun_prop
  have l : 0 ≤ witness (γ 0) := by
    rw [γ.source]
    apply le_max_of_le_left
    norm_num [center,lift,evenW,oddW,start,shift,wind]
  have r : witness (γ 1) ≤ 0 := by
    rw [γ.target]
    norm_num [witness,test,center,lift,evenW,oddW,finish,shift,wind,max_le_iff,min_le_iff]
  obtain ⟨t,ht⟩ := intermediate_value_univ 1 0 c (Set.mem_Icc.mpr ⟨r,l⟩)
  obtain ⟨e,p⟩ := witness_zero ha hb (budget t) ht
  obtain ⟨i,fi,mi⟩ := peak_spec (γ t).1
  obtain ⟨j,fj,mj⟩ := peak_spec (γ t).2
  refine ⟨t,i,j,p.trans_eq fi.symm,fi.trans (e.trans fj.symm),?_⟩
  intro k
  cases k with
  | inl q => exact (mi q).trans fi.ge
  | inr q => exact (mj q).trans (e.symm.trans fi.symm).le

theorem impossible (ha : 0 ≤ a) (hb : a < 3*b)
    (γ : Path (center (start n)) (center (finish n)))
    (budget : ∀ t, drag a b (γ t) < base n a b + (b-a/3)/2) :
    ∃ t, ∀ (P : Coupling (Sites n)) o μ, ¬ Response P o (signal (γ t)) μ := by
  obtain ⟨t,i,j,p,e,m⟩ := handoff ha hb γ budget
  refine ⟨t,?_⟩
  intro P o μ h
  have u := peak h p m
  have v := peak h (p.trans_eq e) (fun k => (m k).trans e.le)
  exact Sum.inl_ne_inr (u.trans v.symm)


omit [NeZero n] in
private theorem mismatch {P : Coupling (Sites n)} {o : Sites n} {h f : Sites n → ℝ}
    {μ δ : ℝ} (r : Response P o h μ) (close : ∀ j, |h j-f j| ≤ δ)
    {j : Sites n} (ne : j ≠ o) (mx : ∀ k, f k ≤ f j) :
    μ*f j ≤ (2+μ)*δ := by
  have upper (k : Sites n) : h k ≤ f j+δ := by linarith [(abs_le.mp (close k)).2,mx k]
  have g := sum_le_sum (s:=univ) (fun k _ => mul_le_mul_of_nonneg_left (upper k) (P.nonneg j k))
  rw [← sum_mul,P.total,← r.law j ne] at g
  have pin := r.pin
  have l : f j-δ ≤ h j := by linarith [(abs_le.mp (close j)).1]
  linarith [mul_le_mul_of_nonneg_left l (show 0 ≤ 1+μ by linarith)]

theorem relative_error (ha : 0 ≤ a) (hb : a < 3*b)
    (γ : Path (center (start n)) (center (finish n)))
    (budget : ∀ t, drag a b (γ t) < base n a b + (b-a/3)/2) :
    ∃ t p, 0 < p ∧ (∀ k, signal (γ t) k ≤ p) ∧ (∃ k, signal (γ t) k = p) ∧
      ∀ (P : Coupling (Sites n)) o h μ δ, Response P o h μ →
        (∀ k, |h k-signal (γ t) k| ≤ δ) → μ/(2+μ)*p ≤ δ := by
  obtain ⟨t,i,j,p,e,m⟩ := handoff ha hb γ budget
  refine ⟨t,_,p,m,⟨Sum.inl i,rfl⟩,?_⟩
  intro P o h μ δ r close
  have pin := r.pin
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm δ]
  by_cases eq : Sum.inl i = o
  · have ne : Sum.inr j ≠ o := by rw [← eq]; simp
    rw [e]; exact mismatch r close ne (fun k => (m k).trans e.le)
  exact mismatch r close eq m
end
end DeepThought.SlipHandoff
