import Mathlib
import DyadicClock
namespace DeepThought.ClockRadius
open DeepThought.ClockCompletion DeepThought.DyadicClock
variable {I A Y : Type} {p : I → ℕ} {x y : Bank I A}

noncomputable def grid (k n : ℕ) : ℝ := (n : ℝ) / 2^k

-- Exact matching of a finite selection, at arbitrarily small positive
-- sample times, from any starting point of the closure.
theorem hit (odd : ∀ i, p i%2=1) (h : cycles p x) (hy : close x y)
    {z} (hz : close x z) (L : List I) {δ : ℝ} (pos : 0 < δ) :
    ∃ k n, 0 < grid k n ∧ grid k n < δ ∧ ∀ i ∈ L, sync z (move p k n y) i := by
  obtain ⟨B,hB⟩ := exists_nat_gt (1/δ)
  obtain ⟨k,n,hn,lt,m⟩ := early odd h hy hz L B
  refine ⟨k,n,by unfold grid; positivity,?_,m⟩
  have e : (B:ℝ)*n < 2^k := by exact_mod_cast lt
  have b := (div_lt_iff₀ pos).mp hB
  unfold grid
  rw [div_lt_iff₀ (by positivity : (0:ℝ) < 2^k)]
  have a := mul_lt_mul_of_pos_right b (show (0:ℝ)<n by positivity)
  have c := mul_lt_mul_of_pos_left e pos
  nlinarith only [a,c]

variable [TopologicalSpace Y]

-- A continuous path of predictions and a uniform error budget,
-- tested only after zero and only in the first unit interval.
def tracks (p : I → ℕ) (y : Bank I A) (loss : Y → Bank I A → ℝ)
    (E : ℝ) (f : ℝ → Y) :=
  ∀ k n, 0 < grid k n → grid k n ≤ 1 → loss (f (grid k n)) (move p k n y) ≤ E

-- Strict violations have finite observational evidence and persist
-- under small changes in the prediction.
def detectable (x : Bank I A) (loss : Y → Bank I A → ℝ) (E : ℝ) :=
  ∀ c z, close x z → E < loss c z → ∃ L : List I, ∃ U : Set Y,
    IsOpen U ∧ c ∈ U ∧ ∀ b ∈ U, ∀ w, close x w → (∀ i ∈ L, sync z w i) → E < loss b w

theorem collapse (odd : ∀ i, p i%2=1) (h : cycles p x) (hy : close x y)
    {loss : Y → Bank I A → ℝ} {E : ℝ} (det : detectable x loss E)
    {f : ℝ → Y} (cont : ContinuousAt f 0) (fit : tracks p y loss E f) :
    ∀ z, close x z → loss (f 0) z ≤ E := by
  intro z hz
  by_contra! bad
  obtain ⟨L,U,op,mem,locality⟩ := det (f 0) z hz bad
  obtain ⟨δ,pos,near⟩ := Metric.mem_nhds_iff.mp (cont.preimage_mem_nhds (op.mem_nhds mem))
  obtain ⟨k,n,t,lt,m⟩ := hit odd h hy hz L (lt_min pos zero_lt_one)
  have u : f (grid k n) ∈ U := near (by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos t]; exact (lt_min_iff.mp lt).1)
  exact (fit k n t (lt_min_iff.mp lt).2.le).not_gt
    (locality _ u _ (preserves odd h hy k n) m)

theorem static (odd : ∀ i, p i%2=1) (h : cycles p x) (hy : close x y)
    {loss : Y → Bank I A → ℝ} {E : ℝ} (det : detectable x loss E) :
    (∃ f : ℝ → Y, Continuous f ∧ tracks p y loss E f) ↔
      ∃ c : Y, ∀ z, close x z → loss c z ≤ E := by
  constructor
  · rintro ⟨f,cf,hf⟩
    exact ⟨f 0,collapse odd h hy det cf.continuousAt hf⟩
  · rintro ⟨c,hc⟩
    exact ⟨fun _ => c,continuous_const,fun k n _ _ => hc _ (preserves odd h hy k n)⟩

theorem radius {Z : Type} [MetricSpace Z] (odd : ∀ i, p i%2=1)
    (h : cycles p x) (hy : close x y) (obs : Bank I A → Z)
    (locality : ∀ z, close x z → ∀ δ : ℝ, 0 < δ → ∃ L : List I,
      ∀ w, close x w → (∀ i ∈ L, sync z w i) → dist (obs z) (obs w) < δ) (E : ℝ) :
    (∃ f : ℝ → Z, Continuous f ∧ tracks p y (fun c z => dist c (obs z)) E f) ↔
      ∃ c : Z, ∀ z, close x z → dist c (obs z) ≤ E := by
  apply static odd h hy
  intro c z hz bad
  change E < dist c (obs z) at bad
  let δ := (dist c (obs z) - E) / 2
  have pos : 0 < δ := by unfold δ; linarith
  obtain ⟨L,m⟩ := locality z hz δ pos
  refine ⟨L,Metric.ball c δ,Metric.isOpen_ball,Metric.mem_ball_self pos,?_⟩
  intro b hb w hw e
  have a := m w hw e
  rw [Metric.mem_ball,dist_comm] at hb
  rw [dist_comm] at a
  change E < dist b (obs w)
  have u := dist_triangle c b (obs z)
  have v := dist_triangle b (obs w) (obs z)
  unfold δ at a hb; linarith

-- Independent of the number of coordinates, one sequence-valued path
-- predicts the signed readouts. Use finite partial sums of squared errors.
noncomputable def signed (w : ℕ → ℝ) (z : Bank ℕ ℕ) (i : ℕ) :=
  if z 0 (i+1) = 0 then w i else -w i

noncomputable def lossAt (w : ℕ → ℝ) (d : ℕ) (b : ℕ → ℝ) (z : Bank ℕ ℕ) :=
  ∑ i ∈ Finset.range d, (b i - signed w z i)^2

private theorem detected (w : ℕ → ℝ) (d : ℕ) (E : ℝ) :
    detectable bank (lossAt w d) E := by
  intro c z _ bad
  have cont : Continuous (fun b => lossAt w d b z) := by
    unfold lossAt; fun_prop
  refine ⟨List.range (d+1),{b | E < lossAt w d b z},
    isOpen_lt continuous_const cont,bad,?_⟩
  intro b hb u _ e
  have eq : lossAt w d b u = lossAt w d b z := by
    unfold lossAt
    apply Finset.sum_congr rfl
    intro i hi
    have a := Finset.mem_range.mp hi
    unfold signed
    rw [e (i+1) (List.mem_range.mpr (by omega)) 0]
  rw [eq]; exact hb

private theorem upper (w : ℕ → ℝ) (d : ℕ) (z : Bank ℕ ℕ) :
    lossAt w d (fun _ => 0) z = ∑ i ∈ Finset.range d, (w i)^2 := by
  unfold lossAt
  apply Finset.sum_congr rfl
  intro i _
  unfold signed; split <;> ring

private theorem cost (w : ℕ → ℝ) (d : ℕ) (c : ℕ → ℝ) (E : ℝ)
    (cover : ∀ z, close bank z → lossAt w d c z ≤ E) :
    ∑ i ∈ Finset.range d, (w i)^2 ≤ E := by
  have a := cover bank (fun _ => ⟨0,fun _ _ _ => rfl⟩)
  have b := cover (DeepThought.ForwardClock.shift 1 bank) (fun _ => ⟨1,fun _ _ _ => rfl⟩)
  have bound : 2 * (∑ i ∈ Finset.range d, (w i)^2) ≤
      lossAt w d c bank + lossAt w d c (DeepThought.ForwardClock.shift 1 bank) := by
    unfold lossAt
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have m : 1 % dial (i+1) = 1 := Nat.mod_eq_of_lt (by unfold dial; omega)
    simp [signed,bank,DeepThought.ForwardClock.shift,m]
    nlinarith [sq_nonneg (c i)]
  linarith

theorem finiteCost (w : ℕ → ℝ) (d : ℕ) (E : ℝ) :
    (∃ f : ℝ → ℕ → ℝ, Continuous f ∧ tracks dial bank (lossAt w d) E f) ↔
      ∑ i ∈ Finset.range d, (w i)^2 ≤ E := by
  rw [static (p:=dial) (x:=bank) (y:=bank) (fun i => by unfold dial; omega)
    (fun i t => Nat.add_mod_right t (dial i)) (fun _ => ⟨0,fun _ _ _ => rfl⟩)
    (detected w d E)]
  constructor
  · rintro ⟨c,h⟩; exact cost w d c E h
  · intro h; exact ⟨fun _ => 0,fun z _ => (upper w d z).le.trans h⟩

theorem infiniteCost (w : ℕ → ℝ) (E : ℝ) :
    (∃ f : ℝ → ℕ → ℝ, Continuous f ∧ ∀ d, tracks dial bank (lossAt w d) E f) ↔
      ∀ d, ∑ i ∈ Finset.range d, (w i)^2 ≤ E := by
  constructor
  · rintro ⟨f,hc,h⟩ d; exact (finiteCost w d E).mp ⟨f,hc,h d⟩
  · intro h
    exact ⟨fun _ _ => 0,continuous_const,fun d _ _ _ _ => (upper w d _).le.trans (h d)⟩
end DeepThought.ClockRadius
