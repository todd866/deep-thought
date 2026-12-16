import ScatterShell
import ScatterFibre

/-! Fix the complete two-sided analogue history and vary the means of
the hidden cells. The unique minimum-energy representative has centred
cells. All energy above the minimum is carried by two scalar sequences. -/
namespace DeepThought.ScatterSplit
open ScatterGate ScatterLine ScatterHistory ScatterConsensus
open ScatterShell (Scalar Pair mass)
noncomputable section

variable {ι : Type} [Fintype ι] [Nonempty ι]

def Same (s t : State ι) : Prop :=
  (∀ n, (step^[n] s).1 = (step^[n] t).1) ∧ (∀ n, (undo^[n] s).1 = (undo^[n] t).1)

def means (u : Line ι) : Scalar := fun n => avg (u n)

def centre (u : Line ι) : Line ι := fun n => err (u n)

def write (u : Line ι) (a : Scalar) : Line ι :=
  fun n i => err (u n) i + a n

def extract (s : State ι) : Pair := (means s.2.1, means s.2.2)

def put (s : State ι) (p : Pair) : State ι := (s.1, write s.2.1 p.1, write s.2.2 p.2)

def base (s : State ι) : State ι := (s.1, centre s.2.1, centre s.2.2)

def minimum (s : State ι) : ℝ := total (base s)

theorem read_write (u : Line ι) (a : Scalar) (n : ℕ) : avg (write u a n) = a n := by
  have h : write u a n = err (u n) + (fun _ => a n) := rfl
  rw [h, avg_add, constant_avg]
  simp [avg, sum_err]

theorem residual (u : Line ι) (a : Scalar) (n : ℕ) : err (write u a n) = err (u n) := by
  funext i
  rw [err, read_write, write, add_sub_cancel_right]

theorem visible (s : State ι) (p : Pair) : Same (put s p) s :=
  (ScatterFibre.both_iff _ _).mpr ⟨rfl, residual _ _, residual _ _⟩

theorem readback (s : State ι) (p : Pair) : extract (put s p) = p :=
  Prod.ext (funext (read_write _ _)) (funext (read_write _ _))

theorem recover {s t : State ι} (h : Same t s) : put s (extract t) = t := by
  obtain ⟨h₀, h₁, h₂⟩ := (ScatterFibre.both_iff t s).mp h
  refine Prod.ext h₀.symm (Prod.ext ?_ ?_)
  · funext n i
    change err (s.2.1 n) i + avg (t.2.1 n) = _
    rw [← h₁, err, sub_add_cancel]
  · funext n i
    change err (s.2.2 n) i + avg (t.2.2 n) = _
    rw [← h₂, err, sub_add_cancel]

omit [Nonempty ι] in
theorem continuous_put (s : State ι) : Continuous (put s) := by
  unfold put write
  fun_prop

omit [Nonempty ι] in
theorem continuous_extract : Continuous (extract (ι := ι)) := by
  unfold extract means avg
  fun_prop

theorem base_finite {s : State ι} (hs : FiniteEnergy s) :
    FiniteEnergy (base s) := ⟨centered hs.1, centered hs.2⟩

theorem means_finite {u : Line ι} (hu : finiteLine u) : ScatterShell.Finite (means u) := by
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_) hu
  have hc : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
  have h : 0 ≤ ScatterGate.sq (err (u n)) := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  change (avg (u n))^2 ≤ ScatterGate.sq (u n)
  linarith [split_sq (u n), mul_le_mul_of_nonneg_right hc (sq_nonneg (avg (u n)))]

private theorem write_balance {u : Line ι} {a : Scalar} (hu : finiteLine u)
    (ha : ScatterShell.Finite a) :
    finiteLine (write u a) ∧
      stored (write u a) = (Fintype.card ι : ℝ) * mass a + stored (centre u) := by
  have hs := Summable.mul_left (Fintype.card ι : ℝ) ha
  have hc : finiteLine (centre u) := centered hu
  have eq (n : ℕ) : ScatterGate.sq (write u a n) =
      (Fintype.card ι : ℝ) * (a n)^2 + ScatterGate.sq (centre u n) := by
    rw [split_sq (write u a n), read_write, residual]
    rfl
  constructor
  · simp only [finiteLine, eq]
    exact hs.add hc
  · unfold stored mass
    simp only [eq]
    rw [hs.tsum_add hc, Summable.tsum_mul_left _ ha]

theorem balance {s : State ι} (hs : FiniteEnergy s) {p : Pair}
    (ha : ScatterShell.Finite p.1) (hb : ScatterShell.Finite p.2) :
    FiniteEnergy (put s p) ∧ total (put s p) =
      minimum s + (Fintype.card ι : ℝ) * (mass p.1 + mass p.2) := by
  obtain ⟨h₁, e₁⟩ := write_balance hs.1 ha
  obtain ⟨h₂, e₂⟩ := write_balance hs.2 hb
  refine ⟨⟨h₁, h₂⟩, ?_⟩
  simp only [total, minimum, base, put, e₁, e₂]
  ring

theorem minimum_same {s t : State ι} (h : Same t s) : minimum t = minimum s := by
  obtain ⟨h₀, h₁, h₂⟩ := (ScatterFibre.both_iff t s).mp h
  exact congrArg total (show base t = base s from
    Prod.ext h₀ (Prod.ext (funext h₁) (funext h₂)))

theorem decomposition {s : State ι} (hs : FiniteEnergy s) :
    total s = minimum s + (Fintype.card ι : ℝ) *
      (mass (extract s).1 + mass (extract s).2) := by
  have h := (balance hs (p := extract s) (means_finite hs.1) (means_finite hs.2)).2
  rwa [recover (s := s) (t := s) ⟨fun _ => rfl, fun _ => rfl⟩] at h

theorem least {s t : State ι} (ht : FiniteEnergy t) (h : Same t s) :
    minimum s ≤ total t := by
  rw [decomposition ht, minimum_same h]
  exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _)
    (add_nonneg (ScatterShell.mass_nonneg _) (ScatterShell.mass_nonneg _)))

omit [Nonempty ι] in
theorem put_zero (s : State ι) : put s 0 = base s := by
  have e (u : Line ι) : write u 0 = centre u := by funext n i; simp [write, centre]
  simp [put, base, e]

theorem base_same (s : State ι) : Same (base s) s := by
  rw [← put_zero]
  exact visible s 0

end
end DeepThought.ScatterSplit
