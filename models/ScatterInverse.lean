import ScatterLevel

/-! An inverse criterion for an arbitrary proposed two-sided assembly
record. Constant mean and square-summable deviations suffice to construct
both halves of the hidden line. The record then sets an exact energy floor. -/

namespace DeepThought.ScatterInverse
open Function ScatterGate ScatterLine ScatterSplit
noncomputable section
variable {ι : Type} [Fintype ι]

def observe (s : State ι) : ℤ → Vec ι
  | .ofNat n => (step^[n] s).1
  | .negSucc n => (undo^[n+1] s).1

def Valid (v : ℤ → Vec ι) : Prop :=
  (∀ k, avg (v k) = avg (v 0)) ∧ (∀ i, Summable (fun k => (err (v k) i)^2))

/-- This expression is used as an energy minimum only for valid records. -/
def price (v : ℤ → Vec ι) : ℝ :=
  (Fintype.card ι : ℝ) * (avg (v 0))^2 +
    (1/4 : ℝ) * (∑ i, ∑' k : ℤ, (err (v k) i)^2) +
    (15/16 : ℝ) * (∑ i, ∑' k : ℤ, (err (v (k+1)) i - err (v k) i)^2)

theorem observe_nat (s : State ι) (n : ℕ) : observe s n = (step^[n] s).1 := rfl

theorem observe_neg (s : State ι) (n : ℕ) : observe s (-n) = (undo^[n] s).1 := by
  cases n <;> rfl

theorem trace_eq (s : State ι) (i : ι) (k : ℤ) :
    err (observe s k) i = ScatterEnvelope.trace s i k := by cases k <;> rfl

theorem same_iff (s t : State ι) : observe s = observe t ↔ Same s t := by
  constructor
  · intro h
    refine ⟨fun n => congrFun h (n : ℤ), fun n => ?_⟩
    simpa only [observe_neg] using congrFun h (-(n : ℤ))
  · rintro ⟨p, m⟩
    funext k
    cases k with
    | ofNat n => exact p n
    | negSucc n => exact m (n+1)

variable [Nonempty ι]

theorem valid_observe {s : State ι} (hs : FiniteEnergy s) : Valid (observe s) := by
  constructor
  · intro k
    cases k with
    | ofNat n => exact mean s n
    | negSucc n =>
      change avg (undo^[n+1] s).1 = avg s.1
      rw [ScatterArrow.backward]
      exact mean (ScatterArrow.reverse s) (n+1)
  · intro i
    simp only [trace_eq]
    exact ScatterEnvelope.trace_summable hs i

theorem price_observe {s : State ι} (hs : FiniteEnergy s) :
    price (observe s) = minimum s := by
  rw [ScatterLevel.from_record hs]
  simp only [price, trace_eq]
  rfl

/-- Realise each time direction on a separate incoming line. The two
initial assemblies agree at zero, so their incoming lines can be joined. -/
theorem realizable (v : ℤ → Vec ι) :
    (∃ s, FiniteEnergy s ∧ observe s = v) ↔ Valid v := by
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact valid_observe hs
  · rintro ⟨hm, he⟩
    have halves (i : ι) := summable_int_iff_summable_nat_and_neg.mp (he i)
    obtain ⟨p, hp, ep⟩ := (ScatterHistory.realizable (fun n : ℕ => v n)).mpr
      ⟨fun n => hm n, fun i => (halves i).1⟩
    obtain ⟨m, hn, em⟩ := (ScatterHistory.realizable (fun n : ℕ => v (-n))).mpr
      ⟨fun n => hm (-n), fun i => (halves i).2⟩
    let s : State ι := (v 0, p.2.1, m.2.1)
    have f := (ScatterFibre.forward_iff s p).mpr ⟨(ep 0).symm, fun _ => rfl⟩
    have b := (ScatterFibre.forward_iff (ScatterArrow.reverse s) m).mpr
      ⟨(em 0).symm, fun _ => rfl⟩
    refine ⟨s, ⟨hp.1, hn.1⟩, ?_⟩
    funext k
    cases k with
    | ofNat n => exact (f n).trans (ep n)
    | negSucc n =>
      change (undo^[n+1] s).1 = _
      rw [ScatterArrow.backward]
      exact (b (n+1)).trans (em (n+1))

theorem possible (v : ℤ → Vec ι) (E : ℝ) :
    (∃ s, FiniteEnergy s ∧ observe s = v ∧ total s = E) ↔ Valid v ∧ price v ≤ E := by
  constructor
  · rintro ⟨s, hs, rfl, e⟩
    refine ⟨valid_observe hs, ?_⟩
    rw [price_observe hs]
    exact (ScatterLevel.possible hs E).mp ⟨s, (same_iff s s).mp rfl, hs, e⟩
  · rintro ⟨hv, he⟩
    obtain ⟨s, hs, rfl⟩ := (realizable v).mpr hv
    rw [price_observe hs] at he
    obtain ⟨t, h, ht, e⟩ := (ScatterLevel.possible hs E).mpr he
    exact ⟨t, ht, (same_iff t s).mpr h, e⟩

end
end DeepThought.ScatterInverse
