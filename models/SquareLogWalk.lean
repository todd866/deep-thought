import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Along a path the observed log products are sums at adjacent vertices.
The final vertex may equal the start. No simplicity assumption is needed. -/
namespace DeepThought.SquareLogWalk
noncomputable section

def alt : List ℝ → ℝ
  | [] => 0
  | a :: rest => a - alt rest

def observations (x y : ℝ) : List ℝ → List ℝ
  | [] => [x + y]
  | z :: rest => (x + z) :: observations z y rest

theorem telescope (x y : ℝ) (xs : List ℝ) :
    alt (observations x y xs) = x + (-1 : ℝ)^xs.length * y := by
  induction xs generalizing x with
  | nil => simp [alt, observations]
  | cons z zs ih =>
    simp only [observations, alt, List.length_cons, ih, pow_succ]
    ring

theorem closedOdd (x : ℝ) (xs : List ℝ) (h : (-1 : ℝ)^xs.length = 1) :
    alt (observations x x xs) = 2*x := by
  rw [telescope, h]
  ring

theorem closedEven (x : ℝ) (xs : List ℝ) (h : (-1 : ℝ)^xs.length = -1) :
    alt (observations x x xs) = 0 := by
  rw [telescope, h]
  ring

theorem recover (x y : ℝ) (oddPath evenPath : List ℝ)
    (ho : (-1 : ℝ)^oddPath.length = 1)
    (he : (-1 : ℝ)^evenPath.length = -1) :
    let a := alt (observations x y oddPath)
    let b := alt (observations x y evenPath)
    a+b = 2*x ∧ a-b = 2*y := by
  dsimp only
  rw [telescope, telescope, ho, he]
  constructor <;> ring

theorem budget (a b r s : ℝ) :
    (a+b)^2*r*s ≤ (r+s)*(s*a^2+r*b^2) := by
  nlinarith [sq_nonneg (s*a-r*b)]

/-- Half the difference of two distances on the parity cover.
    A lifted edge switches the two distance labels. -/
theorem cover (a b c d t : ℝ)
    (h₁ : -t ≤ a-d) (h₂ : a-d ≤ t) (h₃ : -t ≤ b-c) (h₄ : b-c ≤ t) :
    -t ≤ (a-b)/2+(c-d)/2 ∧ (a-b)/2+(c-d)/2 ≤ t := by
  constructor <;> linarith

theorem obstruction (energy sensitivity weight gap radius : ℝ)
    (hs : 0 ≤ sensitivity) (hw : 0 ≤ weight)
    (lift : radius^2 ≤ sensitivity*energy) (cost : weight*energy ≤ gap) :
    weight*radius^2 ≤ sensitivity*gap := by
  calc
    _ ≤ weight*(sensitivity*energy) := mul_le_mul_of_nonneg_left lift hw
    _ = sensitivity*(weight*energy) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left cost hs

end
end DeepThought.SquareLogWalk
