import Conventions

/-!
Finite identifiability for parity observations.

The observations determine a target parity exactly when every silent change of
state has even target parity.  `Worlds.combine` supplies the constructive
certificate, while a silent odd change supplies the two-state ambiguity.
-/
namespace DeepThought.Calibration
open Worlds Conventions

def Compatible (laws : List Law) (x : State) : Prop :=
  laws.all (holds x) = true

def TargetIdentifiable (laws : List Law) (target : List Nat) : Prop :=
  ∀ x y, Compatible laws x → Compatible laws y → parity x target = parity y target

theorem diff_silent {laws : List Law} {x y : State}
    (hx : Compatible laws x) (hy : Compatible laws y) :
    silent laws (fun i => x i ^^ y i) := by
  let v : State := fun i => x i ^^ y i
  have hxy : tick v x = y := by
    funext i
    simp [tick, v]
  have ht : laws.all (holds (tick v x)) = true := by
    rw [hxy]
    exact hy
  exact (locks_iff ⟨x, hx⟩ v).mp ht

theorem identifiable_iff (laws : List Law) (target : List Nat)
    (w : World laws) :
    TargetIdentifiable laws target ↔
      ∀ v, silent laws v → parity v target = false := by
  constructor
  · intro hi v hv
    have hy : Compatible laws (tick v w.state) :=
      (locks_iff w v).mpr hv
    have eq := hi w.state (tick v w.state) w.agrees hy
    have hpar : parity (tick v w.state) target =
        (parity w.state target ^^ parity v target) := by
      change parity (fun i => w.state i ^^ v i) target = _
      exact parity_add w.state v target
    rw [hpar] at eq
    cases hbase : parity w.state target <;> cases hshift : parity v target <;>
      simp [hbase, hshift] at eq ⊢
  · intro hs x y hx hy
    have hv := diff_silent hx hy
    have hp := hs (fun i => x i ^^ y i) hv
    have hpar : parity (fun i => x i ^^ y i) target =
        (parity x target ^^ parity y target) := by
      exact parity_add x y target
    rw [hpar] at hp
    cases hleft : parity x target <;> cases hright : parity y target <;>
      simp [hleft, hright] at hp ⊢

theorem combine_identifies (laws : List Law) (mask : List Bool)
    (target : List Nat) (rhs : Bool)
    (hcombine : combine laws mask = (target, rhs)) :
    ∀ x, Compatible laws x → parity x target = rhs := by
  intro x hx
  have h := combined_law x laws mask hx
  rw [hcombine] at h
  exact h

theorem combine_target_identifiable (laws : List Law) (mask : List Bool)
    (target : List Nat) (rhs : Bool) (hcombine : combine laws mask = (target, rhs)) :
    TargetIdentifiable laws target := by
  intro x y hx hy
  rw [combine_identifies laws mask target rhs hcombine x hx,
    combine_identifies laws mask target rhs hcombine y hy]

theorem silent_odd_ambiguity {laws : List Law} {target : List Nat}
    (w : World laws) (v : State) (hv : silent laws v)
    (hodd : parity v target = true) :
    ∃ x y, Compatible laws x ∧ Compatible laws y ∧
      parity x target ≠ parity y target := by
  refine ⟨w.state, tick v w.state, w.agrees, (locks_iff w v).mpr hv, ?_⟩
  intro heq
  have hp := parity_add w.state v target
  have hpar : parity (tick v w.state) target =
      (parity w.state target ^^ parity v target) := by
    change parity (fun i => w.state i ^^ v i) target = _
    exact hp
  rw [hpar, hodd] at heq
  cases parity w.state target <;> simp_all

theorem wrong_implied_target (laws : List Law) (mask : List Bool)
    (target : List Nat) (rhs : Bool)
    (hcombine : combine laws mask = (target, rhs)) (x : State)
    (hx : Compatible laws x) :
    ¬ holds x (target, !rhs) := by
  intro hwrong
  have htarget := combine_identifies laws mask target rhs hcombine x hx
  have hbad : parity x target = !rhs := beq_iff_eq.mp hwrong
  cases rhs <;> simp_all

theorem wrong_implied_world (laws : List Law) (mask : List Bool)
    (target : List Nat) (rhs : Bool)
    (hcombine : combine laws mask = (target, rhs)) :
    ¬ Nonempty (World (laws ++ [(target, !rhs)])) := by
  rintro ⟨w⟩
  have hall := List.all_eq_true.mp w.agrees
  have hbase : Compatible laws w.state := by
    apply List.all_eq_true.mpr
    intro r hr
    exact hall r (List.mem_append_left _ hr)
  have hwrong := hall (target, !rhs) (List.mem_append_right _ (by simp))
  exact wrong_implied_target laws mask target rhs hcombine w.state hbase hwrong

end DeepThought.Calibration
