import ObserverNoiseless
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Instances.Real.Lemmas

noncomputable section
namespace DeepThought.ObserverCube
open Real
open ObserverNoiseless (sample samplePos)

abbrev Code := ℕ → Set.Icc (-1:ℝ) 1
def digit (x : Set.Icc (-1:ℝ) 1) : ℝ := x.val
def shift (b : Code) : Code := fun n => b (n+1)

def term (b : Code) (t : ℝ) (n : ℕ) :=
  (1/4:ℝ)^n * (digit (b n) * sin (2^n*t))
def hidden (b : Code) (t : ℝ) := ∑' n, term b t n
def signal (b : Code) (t : ℝ) := sin t * (2 + hidden b t)


theorem bound (b : Code) (t : ℝ) (n : ℕ) : ‖term b t n‖ ≤ (1/4:ℝ)^n := by
  have hd : |digit (b n)| ≤ 1 := abs_le.mpr (b n).property
  rw [term, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (show 0 ≤ (1/4:ℝ)^n by positivity)]
  exact mul_le_of_le_one_right (by positivity)
    ((mul_le_of_le_one_left (abs_nonneg _) hd).trans (abs_sin_le_one _))

theorem geom : HasSum (fun n : ℕ => (1/4:ℝ)^n) (4/3) := by
  convert hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num) using 1
  norm_num

theorem bounded (b : Code) (t : ℝ) :
    Summable (term b t) ∧ |hidden b t| ≤ 4/3 :=
  ObserverSeries.major geom (bound b t)

theorem record (b : Code) (t : ℝ) :
    (0 < signal b t ↔ 0 < sin t) ∧ (signal b t = 0 ↔ sin t = 0) := by
  have pos : 0 < 2 + hidden b t := by linarith [(abs_le.mp (bounded b t).2).1]
  simp [signal, pos.ne', mul_pos_iff_of_pos_right pos]

theorem splitSeries (b : Code) (t : ℝ) :
    hidden b t = digit (b 0)*sin t + (1/4)*hidden (shift b) (2*t) := by
  unfold hidden
  rw [(bounded b t).1.tsum_eq_zero_add, ← tsum_mul_left]
  congr 1
  · simp [term]
  · apply tsum_congr
    intro n
    simp only [term, shift, pow_succ, mul_assoc]
    ring

theorem vanishes (b : Code) (t : ℝ) (h : sin t = 0) : hidden b t = 0 := by
  have hz (n : ℕ) : sin (2^n*t) = 0 := by
    induction n with
    | zero => simpa using h
    | succ n ih => rw [pow_succ', mul_assoc, sin_two_mul, ih]; ring
  simp [hidden, term, hz]

theorem headDigit (b : Code) : hidden b (π/2) = digit (b 0) := by
  rw [splitSeries, sin_pi_div_two, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    vanishes _ _ sin_pi]
  ring

theorem isolated (n : ℕ) (b c : Code) (agree : ∀ i < n, b i = c i) :
    hidden b (sample n) - hidden c (sample n) =
      (1/4:ℝ)^n * (digit (b n) - digit (c n)) := by
  induction n generalizing b c with
  | zero => simp [sample, headDigit]
  | succ n ih =>
    have a := ih (shift b) (shift c) (fun i hi => agree (i+1) (by omega))
    unfold shift at a
    rw [sample, splitSeries, splitSeries c, agree 0 (by omega),
      show 2*(sample n/2) = sample n by ring, pow_succ]
    unfold shift
    linarith

theorem contrast (n : ℕ) (b c : Code) (agree : ∀ i < n, b i = c i) :
    signal b (sample n) - signal c (sample n) =
      sin (sample n) * ((1/4:ℝ)^n * (digit (b n) - digit (c n))) := by
  unfold signal
  rw [← isolated n b c agree]
  ring


def trace (b : Code) (n : ℕ) := signal b (sample n)

theorem finitePrefix (b c : Code) (N : ℕ) :
    (∀ i < N, trace b i = trace c i) ↔ (∀ i < N, b i = c i) := by
  constructor
  · intro h i
    induction i using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      have a := contrast n b c (fun j hj => ih j hj (by omega))
      have eq : signal b (sample n) = signal c (sample n) := h n hn
      rw [eq, sub_self] at a
      have nz : (1/4:ℝ)^n ≠ 0 := by positivity
      exact Subtype.ext (sub_eq_zero.mp ((mul_eq_zero.mp
        ((mul_eq_zero.mp a.symm).resolve_left (samplePos n).ne')).resolve_left nz))
  · intro h n hn
    have a := contrast n b c (fun j hj => h j (by omega))
    rw [h n hn, sub_self, mul_zero, mul_zero] at a
    exact sub_eq_zero.mp a

theorem recover : Function.Injective trace := by
  intro b c h
  funext i
  exact (finitePrefix b c (i+1)).mp (fun j _ => congrFun h j) i (by omega)

theorem continuousAtTime (t : ℝ) : Continuous (fun b => signal b t) := by
  have h : Continuous (fun b => hidden b t) := by
    apply continuous_tsum (f := fun n b => term b t n) _ geom.summable (fun n b => bound b t n)
    intro n
    unfold term digit
    fun_prop
  exact continuous_const.mul (continuous_const.add h)

theorem continuousWaveform (b : Code) : Continuous (signal b) := by
  have h : Continuous (hidden b) := by
    apply continuous_tsum (f := fun n t => term b t n) _ geom.summable (fun n t => bound b t n)
    intro n
    unfold term
    fun_prop
  exact continuous_sin.mul (continuous_const.add h)

theorem sampledEmbedding : Topology.IsClosedEmbedding trace :=
  (continuous_pi fun n => continuousAtTime (sample n)).isClosedEmbedding recover

theorem waveformEmbedding : Topology.IsClosedEmbedding signal := by
  apply (continuous_pi continuousAtTime).isClosedEmbedding
  intro b c h
  exact recover (funext fun n => congrFun h (sample n))

end DeepThought.ObserverCube
