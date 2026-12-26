import ContinuousHistory
namespace DeepThought.AutonomousTrace
open ContinuousHistory
variable {X : Type} (F : Equiv.Perm X) (label : X → State)

def step : Equiv.Perm (X × State) where
  toFun z := (F z.1, move z.2 (label z.1))
  invFun z := (F.symm z.1, move z.2 (label (F.symm z.1)))
  left_inv z := by simp [reversible]
  right_inv z := by simp [reversible]

def raw (z : X × State) := read z.2 (false,false) (label z.1)

theorem clock (z : X × State) : bit (raw label z) = (label z.1).2 := by
  rw [raw,cancel]; simp

theorem compute (z : X × State) :
    ((raw label z).1 ^^ (raw label (step F label z)).1) = (label z.1).1 := by
  simp [raw,ContinuousHistory.read,step,move]

def run (z : X × State) (n : ℕ) := (step F label)^[n] z

theorem advance (z : X × State) (n : ℕ) :
    run F label z (n+1) = step F label (run F label z n) :=
  Function.iterate_succ_apply' _ _ _

theorem project (z : X × State) (n : ℕ) :
    (run F label z n).1 = F^[n] z.1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [advance,Function.iterate_succ_apply']
    exact congrArg F ih

theorem decode (z : X × State) (n : ℕ) :
    let r := fun k => raw label (run F label z k)
    ((r n).1 ^^ (r (n+1)).1, bit (r n)) = label (F^[n] z.1) := by
  dsimp only
  rw [advance,compute,clock,project]

theorem assoc (s a b : State) :
    move (move s a) b = move s (move a b) := by
  revert s a b
  decide

def net (x : X) : ℕ → State
  | 0 => (false,false)
  | n+1 => move (net x n) (label (F^[n] x))

theorem trajectory (x : X) (s : State) (n : ℕ) :
    run F label (x,s) n = (F^[n] x, move s (net F label x n)) := by
  induction n with
  | zero => simp [run,net,move]
  | succ n ih =>
    rw [advance,ih,net,Function.iterate_succ_apply',← assoc]
    rfl

def first {Y : Type} (f : Y → Y) (y : Y) (n : ℕ) :=
  0 < n ∧ f^[n] y = y ∧ ∀ k, 0 < k → k < n → f^[k] y ≠ y

theorem short (x : X) (s : State) (n : ℕ) (h : first F x n)
    (zero : net F label x n = (false,false)) :
    first (step F label) (x,s) n := by
  refine ⟨h.1, ?_, ?_⟩
  · change run F label (x,s) n = _
    rw [trajectory,h.2.1,zero]; simp [move]
  · intro k hk lt eq
    apply h.2.2 k hk lt
    have e := project F label (x,s) k
    rw [show run F label (x,s) k = (x,s) from eq] at e
    exact e.symm

theorem fixed (s d : State) : move s d = s ↔ d = (false,false) := by
  revert s d
  decide

theorem double (x : X) (s : State) (n : ℕ) (h : first F x n)
    (odd : net F label x n ≠ (false,false)) :
    first (step F label) (x,s) (n+n) := by
  have cycle (r : State) : (step F label)^[n] (x,r) =
      (x, move r (net F label x n)) := by
    change run F label (x,r) n = _
    rw [trajectory,h.2.1]
  refine ⟨Nat.add_pos_left h.1 _, ?_, ?_⟩
  · rw [Function.iterate_add_apply,cycle,cycle,reversible]
  · intro k hk lt eq
    have e : F^[k] x = x := by
      have a := project F label (x,s) k
      rw [show run F label (x,s) k = (x,s) from eq] at a
      exact a.symm
    rcases lt_trichotomy k n with l|rfl|g
    · exact h.2.2 k hk l e
    · rw [cycle] at eq
      exact odd ((fixed _ _).mp (congrArg Prod.snd eq))
    · apply h.2.2 (k-n) (by omega) (by omega)
      rw [show k = k-n+n by omega,Function.iterate_add_apply,h.2.1] at e
      exact e

def visible := Function.Injective (fun x : X => fun k : ℕ => label (F^[k] x))

theorem reconstruct (h : visible F label) (z w : X × State)
    (eq : ∀ k, raw label (run F label z k) = raw label (run F label w k)) :
    z = w := by
  apply Prod.ext
  · apply h
    funext k
    change label (F^[k] z.1) = label (F^[k] w.1)
    rw [← decode F label z k, ← decode F label w k]
    dsimp only
    rw [eq k,eq (k+1)]
  · have e : raw label z = raw label w := eq 0
    have a : z.2.1 = w.2.1 := congrArg (fun r : Bool × Bool × Bool => r.1) e
    have b : (z.2.1 ^^ z.2.2) = (w.2.1 ^^ w.2.2) := by
      have m := congrArg (fun r : Bool × Bool × Bool => r.2.1) e
      simpa [raw,ContinuousHistory.read,middle,move] using m
    rw [a] at b
    exact Prod.ext a (by simpa using b)

theorem budget {Y : Type} [Fintype Y] (G : Y → Y) (out : Y → Bool × Bool × Bool)
    (y : Y) (z : X × State) (n : ℕ) (h : visible F label)
    (gap : ∀ k, 0 < k → k < n → (step F label)^[k] z ≠ z)
    (matches' : ∀ k, out (G^[k] y) = raw label (run F label z k)) :
    n ≤ Fintype.card Y := by
  let enc := fun i : Fin n => G^[i.val] y
  have sep (i j : Fin n) (lt : i.val < j.val) (e : enc i = enc j) : False := by
    have r : run F label z i.val = run F label z j.val := by
      apply reconstruct F label h
      intro k
      unfold run
      rw [← Function.iterate_add_apply,← Function.iterate_add_apply]
      change raw label (run F label z (k+i.val)) = raw label (run F label z (k+j.val))
      rw [← matches',← matches',Function.iterate_add_apply,Function.iterate_add_apply]
      exact congrArg (fun a => out (G^[k] a)) e
    apply gap (j.val-i.val) (by omega) (by omega)
    apply ((step F label).injective.iterate i.val)
    rw [← Function.iterate_add_apply,show i.val+(j.val-i.val) = j.val by omega]
    exact r.symm
  have inj : Function.Injective enc := by
    intro i j e
    rcases lt_trichotomy i.val j.val with l|m|g
    · exact (sep i j l e).elim
    · exact Fin.ext m
    · exact (sep j i g e.symm).elim
  simpa using Fintype.card_le_of_injective enc inj

theorem infinite_memory {Y : Type} [Fintype Y] (G : Y → Y)
    (out : Y → Bool × Bool × Bool) (y : Y) (z : X × State)
    (h : visible F label) (free : ∀ k, 0 < k → F^[k] z.1 ≠ z.1) :
    ¬ ∀ k, out (G^[k] y) = raw label (run F label z k) := by
  intro eq
  have gap (k : ℕ) (hk : 0 < k) (_ : k < Fintype.card Y + 1)
      (e : (step F label)^[k] z = z) : False := by
    apply free k hk
    rw [← project F label z k]
    exact congrArg Prod.fst e
  exact (Nat.not_succ_le_self _) (budget F label G out y z _ h gap eq)

-- Three-step pulse and alternating clock on one six-state driver.
def pulse (i : Fin 6) : State := (decide (i.val % 3 = 0), decide (i.val % 2 = 1))

theorem pulse_visible : visible (finRotate 6) pulse := by
  have sep : ∀ i j : Fin 6, pulse i = pulse j →
      pulse (finRotate 6 i) = pulse (finRotate 6 j) → i = j := by decide
  intro i j e
  exact sep i j (congrFun e 0) (congrFun e 1)

theorem alternating (z : Fin 6 × State) :
    bit (raw pulse (step (finRotate 6) pulse z)) = !(bit (raw pulse z)) := by
  rw [clock,clock]
  change (pulse (finRotate 6 z.1)).2 = !(pulse z.1).2
  have a : ∀ i : Fin 6, (pulse (finRotate 6 i)).2 = !(pulse i).2 := by decide
  exact a _

theorem twelve (s : State) :
    first (step (finRotate 6) pulse) (0,s) 12 := by
  have h : first (finRotate 6) 0 6 := by
    refine ⟨by decide, by decide, ?_⟩
    intro k hk lt
    interval_cases k <;> decide
  apply double (finRotate 6) pulse 0 s 6 h
  decide

theorem twelve_needed {Y : Type} [Fintype Y] (G : Y → Y)
    (out : Y → Bool × Bool × Bool) (y : Y) (s : State)
    (eq : ∀ k, out (G^[k] y) = raw pulse (run (finRotate 6) pulse (0,s) k)) :
    12 ≤ Fintype.card Y :=
  budget (finRotate 6) pulse G out y (0,s) 12 pulse_visible (twelve s).2.2 eq

end DeepThought.AutonomousTrace
