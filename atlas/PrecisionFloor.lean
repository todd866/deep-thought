import BoundedReadout

namespace DeepThought.PrecisionFloor
open Finset
noncomputable section

/-- Difference of the two parity averages, up to a factor of two. -/
def alt (h : ℝ) : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, f, x => f x
  | m+1, f, x => (alt h m f x - alt h m f (x+h))/2

theorem difference (h : ℝ) (m : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    alt h (m+1) f x = alt h m (fun y => (f y - f (y+h))/2) x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [alt, ih, ih (x+h)]
    rfl

theorem linear (h : ℝ) (m : ℕ) (f g : ℝ → ℝ) (a x : ℝ) :
    alt h m (fun y => a*f y + g y) x = a*alt h m f x + alt h m g x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    simp only [alt, ih]
    ring

theorem vanishes (h : ℝ) (m : ℕ) (x : ℝ) {k : ℕ} (lt : k < m) :
    alt h m (fun y => y^k) x = 0 := by
  induction m generalizing x k with
  | zero => omega
  | succ m ih =>
    rw [difference]
    let c := fun j => -(h^(k-j) * (k.choose j : ℝ))/2
    have split : (fun y : ℝ => (y^k - (y+h)^k)/2) =
        fun y => ∑ j ∈ range k, c j * y^j := by
      funext y
      rw [add_pow, sum_range_succ]
      simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, mul_one]
      rw [add_comm (∑ j ∈ range k, y^j * h^(k-j) * (k.choose j : ℝ)), sub_add_cancel_left,
        ← sum_neg_distrib, sum_div]
      apply sum_congr rfl
      intro j _
      unfold c
      ring
    rw [split]
    suffices ∀ S : Finset ℕ, (∀ j ∈ S, j < m) →
        alt h m (fun y => ∑ j ∈ S, c j * y^j) x = 0 from
      this (range k) (fun j hj => by have := mem_range.mp hj; omega)
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      simp only [sum_empty]
      have e := linear h m (fun _ => 0) (fun _ => 0) 1 x
      simp only [one_mul, zero_add] at e
      linarith
    | @insert a S ha ind =>
      intro hs
      simp only [sum_insert ha]
      rw [linear h m (fun y => y^a) (fun y => ∑ j ∈ S, c j * y^j),
        ih x (hs a (mem_insert_self _ _)), ind (fun j hj => hs j (mem_insert_of_mem hj))]
      ring

theorem commonRecord {x y e : ℝ} (gap : |x-y| ≤ 2*e) :
    |(x+y)/2-x| ≤ e ∧ |(x+y)/2-y| ≤ e := by
  rw [abs_le] at gap
  constructor <;> rw [abs_le] <;> constructor <;> linarith

theorem errorFloor {a b gap : ℝ} (h : gap ≤ a+b) : gap/2 ≤ max a b := by
  linarith [le_max_left a b, le_max_right a b]

end
end DeepThought.PrecisionFloor
