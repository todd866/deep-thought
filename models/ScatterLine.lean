import ScatterGate
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! One autonomous update on an assembly and the two halves of a line.
No cell is reset. Every emitted vector is shifted away from the junction
and is still present in the full state. -/
namespace DeepThought.ScatterLine
open ScatterGate Function
noncomputable section

abbrev Line (ι : Type) := ℕ → Vec ι
abbrev State (ι : Type) := Vec ι × Line ι × Line ι

variable {ι : Type}

def push (v : Vec ι) (u : Line ι) : Line ι
  | 0 => v
  | n+1 => u n

def tail (u : Line ι) : Line ι := fun n => u (n+1)

private lemma restore (u : Line ι) : push (u 0) (tail u) = u := by
  funext n
  cases n <;> rfl

variable [Fintype ι] [Nonempty ι]

def step (s : State ι) : State ι :=
  (visible s.1 (s.2.1 0), tail s.2.1, push (emitted s.1 (s.2.1 0)) s.2.2)

def undo (s : State ι) : State ι :=
  (visible s.1 (s.2.2 0), push (emitted s.1 (s.2.2 0)) s.2.1, tail s.2.2)

private lemma undo_step (s : State ι) : undo (step s) = s := by
  have h := involution (s.1, s.2.1 0)
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  simp only [mix] at h₁ h₂
  simp only [undo, step, push, h₁, h₂, restore]
  rfl

private lemma step_undo (s : State ι) : step (undo s) = s := by
  have h := involution (s.1, s.2.2 0)
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  simp only [mix] at h₁ h₂
  simp only [undo, step, push, h₁, h₂, restore]
  rfl

def whole : Equiv.Perm (State ι) := ⟨step, undo, undo_step, step_undo⟩

theorem reversible : Bijective (step (ι := ι)) := (whole (ι := ι)).bijective

omit [Nonempty ι] in
theorem head (s : State ι) (n k : ℕ) : (step^[n] s).2.1 k = s.2.1 (k+n) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply']
    change (step^[n] s).2.1 (k+1) = _
    rw [ih, show k+1+n = k+n.succ by omega]

theorem mean (s : State ι) (n : ℕ) : avg (step^[n] s).1 = avg s.1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', step, avg_visible, ih]

omit [Nonempty ι] in
theorem step_sub (s t : State ι) : step (s-t) = step s - step t := by
  have h := mix_sub (s.1, s.2.1 0) (t.1, t.2.1 0)
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  simp only [mix, Prod.fst_sub, Prod.snd_sub] at h₁ h₂
  apply Prod.ext
  · exact h₁
  apply Prod.ext
  · rfl
  funext n
  cases n with
  | zero => exact h₂
  | succ => rfl

def finiteLine (u : Line ι) : Prop := Summable (fun n => ScatterGate.sq (u n))

def FiniteEnergy (s : State ι) : Prop := finiteLine s.2.1 ∧ finiteLine s.2.2

def stored (u : Line ι) : ℝ := ∑' n, ScatterGate.sq (u n)

def total (s : State ι) : ℝ := ScatterGate.sq s.1 + stored s.2.1 + stored s.2.2

omit [Nonempty ι] in
private lemma push_ok (v : Vec ι) {u : Line ι} (hu : finiteLine u) : finiteLine (push v u) :=
  (summable_nat_add_iff 1).mp hu

omit [Nonempty ι] in
private lemma tail_ok {u : Line ι} (hu : finiteLine u) : finiteLine (tail u) :=
  (summable_nat_add_iff 1).mpr hu

omit [Nonempty ι] in
theorem stays_finite {s : State ι} (h : FiniteEnergy s) : FiniteEnergy (step s) :=
  ⟨tail_ok h.1, push_ok _ h.2⟩

theorem finite_iff (s : State ι) : FiniteEnergy (step s) ↔ FiniteEnergy s := by
  refine ⟨fun h => ?_, stays_finite⟩
  have back : FiniteEnergy (undo (step s)) := ⟨push_ok _ h.1, tail_ok h.2⟩
  rwa [undo_step] at back

theorem conserved {s : State ι} (h : FiniteEnergy s) : total (step s) = total s := by
  have ha : stored s.2.1 = ScatterGate.sq (s.2.1 0) + stored (tail s.2.1) :=
    Summable.tsum_eq_zero_add h.1
  have hb (v : Vec ι) : stored (push v s.2.2) = ScatterGate.sq v + stored s.2.2 :=
    Summable.tsum_eq_zero_add (push_ok v h.2)
  simp only [total, step, ha, hb]
  linarith [energy s.1 (s.2.1 0)]

omit [Nonempty ι] in
theorem finite_difference {s t : State ι} (hs : FiniteEnergy s) (ht : FiniteEnergy t) :
    FiniteEnergy (s-t) := by
  have sub {u v : Line ι} (hu : finiteLine u) (hv : finiteLine v) : finiteLine (u-v) := by
    unfold finiteLine at *
    refine Summable.of_nonneg_of_le (fun n => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      (fun n => ?_) ((hu.add hv).mul_left 2)
    simp only [ScatterGate.sq, Pi.sub_apply, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    nlinarith [sq_nonneg (u n i + v n i)]
  exact ⟨sub hs.1 ht.1, sub hs.2 ht.2⟩

/-- Visible agreement can improve indefinitely while no two full states
approach each other in squared energy distance. -/
theorem distance {s t : State ι} (hs : FiniteEnergy s) (ht : FiniteEnergy t) (n : ℕ) :
    total (step^[n] s - step^[n] t) = total (s - t) := by
  induction n generalizing s t with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply, iterate_succ_apply,
      ih (stays_finite hs) (stays_finite ht), ← step_sub, conserved (finite_difference hs ht)]

end
end DeepThought.ScatterLine
