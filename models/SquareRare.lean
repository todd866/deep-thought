import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Integer weights aggregated by first sign and total product.
The common denominator per question is 64 * 2 * 4 * 5 = 2560. -/
namespace DeepThought.SquareRare

structure Effect where
  mass : Int
  z : Int
  u : Int
  label : Int

def effects (row : Bool) : List Effect :=
  if row then [⟨14,14,0,0⟩, ⟨25,-7,24,1⟩, ⟨25,-7,-24,-1⟩]
  else [⟨32,0,32,1⟩, ⟨32,0,-32,-1⟩]

def signs : List Int := [-1,1]

def outcomes (row col : Bool) : List (Int × Bool) :=
  (effects row).flatMap fun e =>
  signs.flatMap fun v =>
  signs.flatMap fun a =>
  signs.map fun b =>
  let weight := 5*e.mass + (if col then 0 else 3*a*e.z) +
    (if col then 5 else 4)*b*v*e.u
  let alice := if row then (if e.label == 0 then 1 else -e.label*v) else e.label*v
  let bob := if col then b else if a == -1 && b == -1 then -1 else 1
  (weight, alice*bob == (if row && col then -1 else 1))

def valid (row col : Bool) : Bool :=
  let xs := outcomes row col
  xs.all (fun x => decide (0 ≤ x.1)) && (xs.map Prod.fst).sum == 2560

def wins (row col : Bool) : Int :=
  (((outcomes row col).filter Prod.snd).map Prod.fst).sum

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem normalized :
    valid false false = true ∧ valid false true = true ∧
    valid true false = true ∧ valid true true = true := by decide

theorem cells :
    wins false false = 1792 ∧ wins false true = 2560 ∧
    wins true false = 1120 ∧ wins true true = 2240 := by decide

theorem advantage :
    720*(5*2560 + wins false false + wins false true +
      wins true false + wins true true) = 641*(9*2560) ∧
    641*9 > 8*720 := by decide

theorem tangent (d z u : Int) (hd : 0 ≤ d) (hz : -d ≤ z) (hu : z ≤ d)
    (disk : z^2 + u^2 ≤ d^2) :
    20*d+12*z ≤ 25*d+7*z ∧ 24*u ≤ 25*d+7*z ∧ -24*u ≤ 25*d+7*z := by
  have h : (24*u)^2 ≤ (25*d+7*z)^2 := by
    nlinarith [sq_nonneg (25*z+7*d)]
  have hn : 0 ≤ 25*d+7*z := by omega
  refine ⟨by omega, ?_, ?_⟩
  · by_contra! lt
    nlinarith [mul_pos (sub_pos.mpr lt) (show 0 < 24*u+(25*d+7*z) by omega)]
  · by_contra! lt
    nlinarith [mul_pos (sub_pos.mpr lt) (show 0 < -24*u+(25*d+7*z) by omega)]

end DeepThought.SquareRare
