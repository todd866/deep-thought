import Mathlib
namespace DeepThought.ParitySource

-- Adjacent boundary masks. Each source bit consumes one new mask.
def read (a : Bool) : List (Bool × Bool) → List Bool
  | [] => []
  | (x,b)::xs => (x ^^ a ^^ b) :: read b xs

def masks (a : Bool) : List (Bool × Bool) → List Bool
  | [] => []
  | (x,y)::xs =>
    let b := x ^^ a ^^ y
    b :: masks b xs

theorem decode (a : Bool) (xs : List (Bool × Bool)) :
    masks a ((xs.map Prod.fst).zip (read a xs)) = xs.map Prod.snd := by
  induction xs generalizing a with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨x,b⟩ := p
    cases x <;> cases b <;> cases a <;> simp [read,masks,ih]

theorem encode (a : Bool) (xs : List (Bool × Bool)) :
    read a ((xs.map Prod.fst).zip (masks a xs)) = xs.map Prod.snd := by
  induction xs generalizing a with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨x,b⟩ := p
    cases x <;> cases b <;> cases a <;> simp [read,masks,ih]

noncomputable section
-- Symmetric two-state transition with probability p of staying.
def move (p : ℝ) (x y : ℝ) := p*x+(1-p)*y

theorem invert (p x y : ℝ) (hp : 2*p ≠ 1)
    (e : move p x y = 0) (f : move p y x = 0) : x = 0 ∧ y = 0 := by
  unfold move at e f
  have h : (2*p-1)*(x-y) = 0 := by linarith
  have z := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hp)
  constructor <;> linarith

-- The split matrix is [[A,B],[B,A]]. Its sum and difference act separately.
theorem split (A B : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))
    (hs : Function.Injective (A+B)) (hd : Function.Injective (A-B))
    (x y : Fin 2 → ℝ) (e : A x + B y = 0) (f : B x + A y = 0) :
    x = 0 ∧ y = 0 := by
  have s : x+y = 0 := hs (by simp only [map_add,map_zero,LinearMap.add_apply]; linear_combination (norm := abel) e + f)
  have d : x-y = 0 := hd (by simp only [map_sub,map_zero,LinearMap.sub_apply]; linear_combination (norm := abel) e - f)
  have eq := sub_eq_zero.mp d
  subst y
  have z : x = 0 := by
    ext i
    have h := congrFun s i
    simp only [Pi.add_apply,Pi.zero_apply] at h ⊢
    linarith
  exact ⟨z,z⟩
end
end DeepThought.ParitySource
