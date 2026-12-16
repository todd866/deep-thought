import ScatterResolution
import ScatterLoads

/-! Compare two scans to the reference. The full visible history and
total remain exact. The two scans can have different error bounds. -/
namespace DeepThought.ScatterScans
open ScatterGate ScatterLine ScatterCube ScatterSplit ScatterPairs ScatterRepeat
open ScatterTolerance (μ barrier)
open ScatterShell (Pair mass)
noncomputable section

def both (p : Cube) (α β : ℝ) : Set (State Bool) :=
  {s | s ∈ ScatterPhase.room p Set.univ (fun _ => α) ∧ ∀ n, |delta p s n| ≤ β}

/-- Incoming squared mean load relative to the reference. -/
def changeIn (p : Cube) (v : Pair) (n : ℕ) : ℝ := 2 * (v.1 n)^2 - barrier p n

def out (v : Pair) (n : ℕ) : ℝ := 2 * (v.2 n)^2

theorem first {s : State Bool} {p : Cube} (h : Same s (seed p)) (n : ℕ) :
    loadAt s n - (1/4 : ℝ)^n = changeIn p (extract s) n + out (extract s) n := by
  rw [offset h, mode_sq, changeIn, out, barrier]
  ring

theorem incoming {s : State Bool} {p : Cube} (h : Same s (seed p)) (n : ℕ) :
    ScatterGate.sq (s.2.1 n) = ScatterGate.sq (tape p n) + changeIn p (extract s) n := by
  have eq : err (s.2.1 n) = err (tape p n) := ((ScatterFibre.both_iff _ _).mp h).2.1 n
  rw [split_sq, split_sq (tape p n), eq]
  norm_num [changeIn, barrier, μ, extract, means]
  ring

theorem emitted_load {s : State Bool} {p : Cube} (h : Same s (seed p)) (n : ℕ) :
    outgoing s n = out (extract s) n := by
  have eq : err (s.2.2 n) = 0 := by
    rw [((ScatterFibre.both_iff _ _).mp h).2.2 n]
    funext i
    simp [seed, err, avg]
  rw [outgoing, split_sq, eq, show ScatterGate.sq (0 : Vec Bool) = 0 by simp [ScatterGate.sq]]
  norm_num [out, extract, means]

theorem junction {s : State Bool} {p : Cube} (h : Same s (seed p)) :
    delta p s 0 = changeIn p (extract s) 0 + changeIn p (extract s) 1 := by
  have init : s.1 = (seed p).1 := h.1 0
  have one : visible s.1 (s.2.1 0) = visible (seed p).1 (tape p 0) := h.1 1
  have e := energy s.1 (s.2.1 0)
  rw [one, incoming h 0] at e
  change ScatterGate.sq (s.2.1 1) + ScatterGate.sq (emitted s.1 (s.2.1 0)) -
    (ScatterGate.sq (tape p 1) + ScatterGate.sq (emitted (seed p).1 (tape p 0))) = _
  rw [incoming h 1]
  linarith [energy (seed p).1 (tape p 0), congrArg ScatterGate.sq init]

theorem remote {s : State Bool} {p : Cube} (h : Same s (seed p)) (n : ℕ) :
    delta p s (n+1) = changeIn p (extract s) (n+2) + out (extract s) n := by
  change ScatterGate.sq (s.2.1 (n+2)) + outgoing s n -
    (ScatterGate.sq (tape p (n+2)) + ScatterGate.sq (0 : Vec Bool)) = _
  rw [incoming h, emitted_load h, show ScatterGate.sq (0 : Vec Bool) = 0 by simp [ScatterGate.sq]]
  ring

theorem level {p : Cube} {v : Pair} (hv : v ∈ ScatterShell.shell (mass (μ p))) :
    put (seed p) v ∈ ScatterLevel.level (seed p) (178/3) := by
  have he := balance (budget p).1 (p := v) hv.1 hv.2.1
  have hb := decomposition (budget p).1
  have hz : (extract (seed p)).2 = 0 := by funext n; simp [extract, seed, means, avg]
  rw [hz, ScatterShell.mass_zero, add_zero, (budget p).2] at hb
  refine ⟨ScatterSplit.visible _ _, he.1, ?_⟩
  rw [he.2, hv.2.2]
  exact hb.symm

theorem admit {p : Cube} {α β : ℝ} {v : Pair}
    (hv : v ∈ ScatterShell.shell (mass (μ p)))
    (a : ∀ i, |changeIn p v i + out v i| ≤ α)
    (b : |changeIn p v 0 + changeIn p v 1| ≤ β)
    (c : ∀ i, |changeIn p v (i+2) + out v i| ≤ β) :
    put (seed p) v ∈ both p α β := by
  have h := level hv
  refine ⟨⟨h, fun i _ => ?_⟩, fun n => ?_⟩
  · rw [first h.1, readback]
    exact a i
  · cases n with
    | zero => rw [junction h.1, readback]; exact b
    | succ i => rw [remote h.1, readback]; exact c i

/-- The same outgoing component enters both scans. Eliminating it gives
a lower bound for the incoming squared mean at every index. -/
theorem forced {s : State Bool} {p : Cube} {α β : ℝ} (h : s ∈ both p α β) (n : ℕ) :
    barrier p n - barrier p (n+2) - (α+β) ≤ 2 * ((extract s).1 n)^2 := by
  have a := (abs_le.mp (h.1.2 n (Set.mem_univ _))).1
  have b := (abs_le.mp (h.2 (n+1))).2
  rw [first h.1.1.1, changeIn] at a
  rw [remote h.1.1.1, changeIn] at b
  linarith [sq_nonneg ((extract s).1 (n+2))]

end
end DeepThought.ScatterScans
