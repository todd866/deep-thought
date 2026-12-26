import Mathlib
namespace DeepThought.TritRelay
open Function

abbrev T := Fin 3
abbrev State := T × T × T × T × T
def start : State := (0,0,0,0,0)
def wire (x : T) : Bool := decide (x = 2)
def next (b : Bool) (x : T) : T := if b then x+1 else 2-x

def step (s : State) : State :=
  let (a,b,c,d,e) := s
  (a+1,next (wire a) b,next (wire b) c,next (wire c) d,next (wire d) e)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem returns : step^[243] start = start := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem still_moving : step^[81] start ≠ start := by decide +kernel

theorem period : minimalPeriod step start = 243 := by
  have h : IsPeriodicPt step (3^5) start := returns
  obtain ⟨a,le,e⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp h.minimalPeriod_dvd
  by_cases eq : a = 5
  · rw [e,eq]; decide
  · have bad : minimalPeriod step start ∣ 3^4 := by
      rw [e]; exact Nat.pow_dvd_pow 3 (by omega)
    exact (still_moving (isPeriodicPt_iff_minimalPeriod_dvd.mpr bad)).elim

theorem full : Fintype.card State = minimalPeriod step start := by
  rw [period]
  simp [State,T]

theorem repeated {i j : ℕ} (le : i ≤ j) (eq : step^[i] start = step^[j] start) :
    243 ∣ j-i := by
  have pad : step^[i*243] start = start := by
    change IsPeriodicPt step (i*243) start
    rw [isPeriodicPt_iff_minimalPeriod_dvd,period]
    exact dvd_mul_left _ _
  have back := congrArg (step^[i*243-i]) eq
  rw [← iterate_add_apply,← iterate_add_apply,Nat.sub_add_cancel (by omega),
      show i*243-i+j = j-i+i*243 by omega,iterate_add_apply,pad] at back
  rw [← period]
  exact (show IsPeriodicPt step (j-i) start from back.symm).minimalPeriod_dvd

theorem distinguish (t : ℕ) : Injective (fun i : Fin 243 =>
    step^[t + (2*i.val+1)] start) := by
  intro i j eq
  apply Fin.ext
  by_cases h : i.val ≤ j.val
  · have z := repeated (by omega : t+(2*i.val+1) ≤ t+(2*j.val+1)) eq
    omega
  · have z := repeated (by omega : t+(2*j.val+1) ≤ t+(2*i.val+1)) eq.symm
    omega

theorem covers (t : ℕ) : Bijective (fun i : Fin 243 =>
    step^[t + (2*i.val+1)] start) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  exact ⟨distinguish t, by rw [Fintype.card_fin,full,period]⟩

end DeepThought.TritRelay
