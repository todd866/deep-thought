import Mathlib
namespace DeepThought.ArrowSlip
open DeepThought.ArrowRepair

def routes := [block false, block true, false :: block true]
def windows (w : List Bool) := (List.range w.length).map fun i =>
  ((tailBits ++ w).drop i).take 11
def support := (routes.flatMap windows).eraseDups

theorem firstReturns : routes.all (fun w =>
    ((tailBits ++ w).drop w.length == tailBits) &&
    !(((windows w).map (fun e => e.drop 1)).dropLast.contains tailBits)) = true := by
  decide

set_option maxHeartbeats 10000000 in
theorem separation : support.all (fun a =>
    support.all (fun b => decide (3 ≤ distance a b.reverse))) = true := by
  decide

theorem direction (a b y : List Bool) (ha : a ∈ support) (hb : b ∈ support)
    (hay : a.length = y.length) (hyb : y.length = b.length)
    (he : distance a y ≤ 1) : 1 < distance y b.reverse := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp separation a ha) b hb
  simp only [decide_eq_true_eq] at h
  have t := triangle a y b.reverse hay (by simpa using hyb)
  omega

theorem longReturns (n : ℕ) (h : 110 ≤ n) :
    ∃ a b : ℕ, n = 11*a + 12*b := by
  exact ⟨n / 11 - n % 11, n % 11, by omega⟩

theorem noCommonClock (d : ℕ) (ha : d ∣ 11) (hb : d ∣ 12) : d = 1 := by
  have h : d ∣ 12 - 11 := Nat.dvd_sub hb ha
  exact Nat.eq_one_of_dvd_one h
end DeepThought.ArrowSlip
