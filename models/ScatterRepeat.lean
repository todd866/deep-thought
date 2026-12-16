import ScatterTorus

/-! Repeat exactly the same paired measurement after one physical tick.
At the junction the discrepancy is the negative of the first two
outgoing loads. Further away it is a difference two indices apart. -/
namespace DeepThought.ScatterRepeat
open ScatterGate ScatterLine ScatterCube ScatterPairs ScatterTorus
noncomputable section

def outgoing (s : State Bool) (n : ℕ) := ScatterGate.sq (s.2.2 n)

def delta (p : Cube) (s : State Bool) (n : ℕ) :=
  loadAt (step s) n - loadAt (step (seed p)) n

def twice (p : Cube) : Set (State Bool) :=
  {s | s ∈ paired p ∧ ∀ n, delta p s n = 0}

variable {p : Cube} {s : State Bool}

theorem nonneg (s : State Bool) (n : ℕ) : 0 ≤ outgoing s n :=
  by unfold outgoing ScatterGate.sq; exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem split (h : s ∈ paired p) (n : ℕ) :
    ScatterGate.sq (s.2.1 n) = ScatterGate.sq (tape p n) - outgoing s n := by
  rw [cell]
  exact eq_sub_of_add_eq (h.2 n)

theorem junction (h : s ∈ paired p) :
    delta p s 0 = -(outgoing s 0 + outgoing s 1) := by
  have init : s.1 = (seed p).1 := h.1.1.1 0
  have one : visible s.1 (s.2.1 0) = visible (seed p).1 (tape p 0) := h.1.1.1 1
  have e := energy s.1 (s.2.1 0)
  rw [one, split h 0] at e
  change ScatterGate.sq (s.2.1 1) + ScatterGate.sq (emitted s.1 (s.2.1 0)) -
    (ScatterGate.sq (tape p 1) + ScatterGate.sq (emitted (seed p).1 (tape p 0))) = _
  rw [split h 1]
  linarith [energy (seed p).1 (tape p 0), congrArg ScatterGate.sq init]

theorem remote (h : s ∈ paired p) (n : ℕ) :
    delta p s (n+1) = outgoing s n - outgoing s (n+2) := by
  change ScatterGate.sq (s.2.1 (n+2)) + outgoing s n -
    (ScatterGate.sq (tape p (n+2)) + ScatterGate.sq (0 : Vec Bool)) = _
  rw [split h, show ScatterGate.sq (0 : Vec Bool) = 0 by simp [ScatterGate.sq]]
  ring

/-- Repeat only the first N+1 pairs. This determines the individual
incoming loads through index N+1, one cell beyond the last repeated pair. -/
theorem prefix_iff (h : s ∈ paired p) (N : ℕ) :
    (∀ n ≤ N, delta p s n = 0) ↔ ∀ n ≤ N+1, outgoing s n = 0 := by
  constructor
  · intro d
    have base := d 0 (Nat.zero_le _)
    rw [junction h] at base
    have l := nonneg s 0
    have r := nonneg s 1
    intro n
    induction n using Nat.twoStepInduction with
    | zero => intro _; linarith
    | one => intro _; linarith
    | more i ih _ =>
      intro hi
      have e := d (i+1) (by omega)
      rw [remote h, ih (by omega)] at e
      linarith
  · intro a n hn
    cases n with
    | zero => rw [junction h, a 0 (by omega), a 1 (by omega), add_zero, neg_zero]
    | succ i => rw [remote h, a i (by omega), a (i+2) (by omega), sub_self]

theorem twice_eq (p : Cube) : twice p = ScatterJoint.profile p := by
  ext s
  constructor
  · rintro ⟨h, d⟩
    refine ⟨h.1, fun n => ?_⟩
    have z := (prefix_iff h n).mp (fun i _ => d i) n (by omega)
    rw [split h n, z, sub_zero, cell]
  · intro h
    have f := h
    rw [ScatterJoint.profile_eq] at f
    have ho := ScatterExact.exhausted f
    have zero (n : ℕ) : outgoing s n = 0 := by simp [outgoing, ho, ScatterGate.sq]
    have a : s ∈ paired p :=
      ⟨h.1, fun n => by
        change ScatterGate.sq (s.2.1 n) + outgoing s n = _
        rw [h.2 n, zero, add_zero]⟩
    exact ⟨a, fun n => (prefix_iff a n).mpr (fun i _ => zero i) n le_rfl⟩

theorem cantor (p : Cube) : Nonempty ((ℕ → Bool) ≃ₜ ↥(twice p)) := by
  rw [twice_eq]
  exact ScatterJoint.cantor p

end
end DeepThought.ScatterRepeat
