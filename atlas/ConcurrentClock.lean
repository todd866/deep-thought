import Mathlib
namespace DeepThought.ConcurrentClock

-- A forbidden corner must become either 01 or 10 after choosing blanks.
def valid (x y u v : Bool) : Prop := (x ^^ u) ≠ (y ^^ v)

theorem relative (x y u v u' v' : Bool) (h : valid x y u v) :
    valid x y u' v' ↔ (u ^^ u') = (v ^^ v') := by
  unfold valid at *
  revert h
  revert x y u v u' v'
  decide

-- Propagation of blank choices over all paths of constrained pairs.
theorem propagation {I : Type} (R : I → I → Prop) (u v : I → Bool)
    (edge : ∀ i j, R i j → (u i ^^ v i) = (u j ^^ v j))
    (i j : I) (path : Relation.ReflTransGen R i j) :
    (u i ^^ v i) = (u j ^^ v j) := by
  induction path with
  | refl => rfl
  | tail _ e ih => exact ih.trans (edge _ _ e)

variable {E G : Type} [Group G]

-- Program words multiply in execution order (a right action).
def run (f : E → G) (xs : List E) : G := (xs.map f).prod

theorem swap (f : E → G) (a b : E) (xs ys : List E) :
    run f (xs ++ a :: b :: ys) = run f (xs ++ b :: a :: ys) ↔
      Commute (f a) (f b) := by
  simp only [run,List.map_append,List.map_cons,List.prod_append,List.prod_cons,
    mul_left_cancel_iff]
  rw [← mul_assoc, ← mul_assoc, mul_right_cancel_iff]
  rfl

inductive Step (R : E → E → Prop) : List E → List E → Prop
  | exchange (xs ys : List E) (a b : E) (h : R a b) :
      Step R (xs ++ a :: b :: ys) (xs ++ b :: a :: ys)

theorem consistent (f : E → G) (R : E → E → Prop)
    (ok : ∀ i j, R i j → Commute (f i) (f j))
    (x y : List E) (h : Relation.ReflTransGen (Step R) x y) :
    run f x = run f y := by
  induction h with
  | refl => rfl
  | tail _ e ih =>
    cases e with
    | exchange xs ys a b r => exact ih.trans ((swap f a b xs ys).mpr (ok _ _ r))

theorem backwards (f : E → G) (xs : List E) :
    run (fun i => (f i)⁻¹) xs.reverse = (run f xs)⁻¹ := by
  induction xs with
  | nil => simp [run]
  | cons x xs ih =>
    simp only [run,List.reverse_cons,List.map_append,List.prod_append,
      List.map_nil,List.prod_nil,mul_one,List.map_cons,List.prod_cons,mul_inv_rev] at *
    rw [ih]

theorem flip (x g y : G) : x*g*y = x*g⁻¹*y ↔ g*g = 1 := by
  rw [mul_right_cancel_iff,mul_left_cancel_iff]
  exact eq_inv_iff_mul_eq_one

end DeepThought.ConcurrentClock
