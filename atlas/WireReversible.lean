import WireClock
import BlankOrbit

/-! A one-way sensor drives a reversible reader. All starts use the same
memory, independent of the wire and its phase. The guarantee is exact on
every subsequent step after an arbitrary finite training interval. -/
namespace DeepThought.WireReversible
open WireClock
open scoped Classical
noncomputable section

structure Reader (O A M : Type) where
  start : M
  step : O → Equiv.Perm M
  read : M → O → A

variable {O A M : Type} {N : ℕ} {w : Word}

def run (r : Reader O A M) (input : ℕ → O) : ℕ → Equiv.Perm M
  | 0 => Equiv.refl M
  | t+1 => (run r input t).trans (r.step (input t))

def output (r : Reader O A M) (input : ℕ → O) (t : ℕ) : A :=
  r.read (run r input t r.start) (input t)

theorem periodic_run (r : Reader O A M) {f : ℕ → O} {P : ℕ}
    (cyc : ∀ i, f (i+P) = f i) (j : ℕ) (x : M) :
    run r f (P*j) x = (run r f P)^[j] x := by
  have tail (t : ℕ) (y : M) : run r f (t+P) y = run r f t (run r f P y) := by
    induction t with
    | zero => simp [run]
    | succ t ih =>
      rw [show t.succ+P = (t+P)+1 by omega]
      simp only [run,Equiv.trans_apply,ih,cyc]
  induction j generalizing x with
  | zero => simp [run]
  | succ j ih =>
    rw [Nat.mul_succ,tail]
    rw [ih,Function.iterate_succ_apply]

-- A wrong initial answer recurs in every block of |M| whole periods
-- at that phase. This does not require the input period to be primitive.
theorem recurrent_error [Fintype M] (r : Reader O A M) {f : ℕ → O} {P : ℕ}
    (cyc : ∀ i, f (i+P) = f i) {y : A} (bad : r.read r.start (f 0) ≠ y)
    (n : ℕ) : ∃ j ≥ n, j < n + Fintype.card M ∧ output r f (P*j) ≠ y := by
  let lap : BlankOrbit.Reader A M := ⟨r.start,fun m => r.read m (f 0),fun _ => run r f P⟩
  obtain ⟨j,lo,hi,err⟩ := BlankOrbit.relapse lap y bad n
  have eq (i : ℕ) : f (P*i) = f 0 := by
    induction i with
    | zero => simp
    | succ i ih => rw [Nat.mul_succ,cyc,ih]
  refine ⟨j,lo,hi,?_⟩
  rw [output,periodic_run r cyc,eq]
  exact err

def Solves (N : ℕ) (sensor : Word → O) (target : Word → A) (r : Reader O A M) :=
  ∀ w, Live N w → ∃ H, ∀ t ≥ H,
    output r (fun i => sensor (move w i)) t = target (move w t)

def Possible (N : ℕ) (sensor : Word → O) (target : Word → A) :=
  ∃ m : ℕ, ∃ r : Reader O A (Fin m), Solves N sensor target r

theorem instant [Fintype M] {sensor : Word → O} {target : Word → A}
    {r : Reader O A M} (ok : Solves N sensor target r) (hn : 0 < N) (h : Live N w) :
    r.read r.start (sensor w) = target w := by
  have back (t : ℕ) : move w (t+(N+N)) = move w t := by
    funext i
    unfold move
    rw [← Nat.add_assoc,h.cycle]
  have loop (j : ℕ) : move w ((N+N)*j) = w := by
    funext i
    exact multiple h.cycle j i
  let f := fun i => sensor (move w i)
  have cyc (i : ℕ) : f (i+(N+N)) = f i := by unfold f; rw [back]
  obtain ⟨H,stable⟩ := ok w h
  by_contra bad
  have err : r.read r.start (f 0) ≠ target w := bad
  obtain ⟨j,lo,_,wrong⟩ := recurrent_error r cyc err H
  have t := stable ((N+N)*j) (le_trans lo (Nat.le_mul_of_pos_left _ (by omega)))
  rw [loop] at t
  exact wrong t

theorem factor (hn : 0 < N) (sensor : Word → O) (target : Word → A) :
    Possible N sensor target ↔ ∃ g : O → A, ∀ w, Live N w → g (sensor w) = target w := by
  constructor
  · rintro ⟨m,r,h⟩
    exact ⟨r.read r.start,fun _ live => instant h hn live⟩
  · rintro ⟨g,h⟩
    refine ⟨1,⟨0,fun _ => Equiv.refl _,fun _ => g⟩,?_⟩
    intro w live
    exact ⟨0,fun t _ => h _ (moved live t)⟩

theorem obstruct {sensor : Word → O} {target : Word → A}
    (hn : 0 < N) {x y : Word} (a : Live N x) (b : Live N y)
    (same : sensor x = sensor y) (diff : target x ≠ target y) :
    ¬ Possible N sensor target := by
  intro ok
  obtain ⟨g,h⟩ := (factor hn sensor target).mp ok
  exact diff ((h x a).symm.trans ((congrArg g same).trans (h y b)))

end
end DeepThought.WireReversible
