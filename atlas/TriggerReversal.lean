import MirrorProgram
namespace DeepThought.TriggerReversal
open DeepThought.MirrorProgram
noncomputable section

abbrev Word (A : Type*) (n : ℕ) := Fin (n+1) → Option A
variable {A X : Type*} {n : ℕ}

def flip (w : Word A n) : Word A n := fun i => w i.rev

theorem flip_twice (w : Word A n) : flip (flip w) = w := by
  funext i
  simp [flip]

/-- Unnormalised score for guessing the direction of an accepted clip.
The two directions have equal prior. Divide by twice the accepted mass. -/
def score [Fintype X] (μ : X → ℝ) (W : X → Word A n)
    (g d : Word A n → ℝ) : ℝ :=
  ∑ x, μ x * (g (W x) * d (W x) + g (W x) * (1 - d (flip (W x))))

def choose (g : Word A n → ℝ) (w : Word A n) : ℝ :=
  if g (flip w) ≤ g w then 1 else 0

theorem legal (g : Word A n → ℝ) (w : Word A n) :
    0 ≤ choose g w ∧ choose g w ≤ 1 := by
  unfold choose
  split <;> norm_num

variable [Fintype X] {F R : X → X} {out : X → Option A} {μ : X → ℝ}
  (m : Mirror F R out) (stat : ∀ x, μ (F x) = μ x) (even : ∀ x, μ (R x) = μ x)
include m stat even

theorem paired (g d : Word A n → ℝ) :
    score μ (trace F out n) g d =
      ∑ x, μ x * (g (trace F out n x) * d (trace F out n x) +
        g (flip (trace F out n x)) * (1 - d (trace F out n x))) := by
  have e := no_direction m n μ stat even (fun w => g w * (1 - d (flip w)))
  change _ = ∑ x, μ x * (g (flip (trace F out n x)) *
    (1 - d (flip (flip (trace F out n x))))) at e
  simp only [flip_twice] at e
  unfold score
  simp only [mul_add, Finset.sum_add_distrib]
  rw [e]

theorem optimum (g : Word A n → ℝ) :
    score μ (trace F out n) g (choose g) =
      ∑ x, μ x * max (g (trace F out n x)) (g (flip (trace F out n x))) := by
  rw [paired m stat even]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold choose
  split
  · next h => simp [max_eq_left h]
  · next h => simp [max_eq_right (le_of_not_ge h)]

theorem bound (pos : ∀ x, 0 ≤ μ x) (g d : Word A n → ℝ)
    (legal_d : ∀ w, 0 ≤ d w ∧ d w ≤ 1) :
    score μ (trace F out n) g d ≤ score μ (trace F out n) g (choose g) := by
  rw [paired m stat even, optimum m stat even]
  refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (pos x)
  generalize trace F out n x = w
  calc
    _ ≤ max (g w) (g (flip w)) * d w + max (g w) (g (flip w)) * (1 - d w) :=
      add_le_add (mul_le_mul_of_nonneg_right (le_max_left ..) (legal_d w).1)
        (mul_le_mul_of_nonneg_right (le_max_right ..) (sub_nonneg.mpr (legal_d w).2))
    _ = _ := by ring

theorem symmetric (g d : Word A n → ℝ) (h : ∀ w, g (flip w) = g w) :
    score μ (trace F out n) g d = ∑ x, μ x * g (trace F out n x) := by
  rw [paired m stat even]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [h]
  ring

/-- A binary trigger is itself an optimal decoder. -/
theorem trigger (g : Word A n → ℝ) (bit : ∀ w, g w = 0 ∨ g w = 1) :
    score μ (trace F out n) g g = score μ (trace F out n) g (choose g) := by
  rw [paired m stat even, optimum m stat even]
  refine Finset.sum_congr rfl fun x _ => ?_
  generalize trace F out n x = w
  rcases bit w with h | h <;> rcases bit (flip w) with k | k <;> norm_num [h,k]

theorem accuracy (g : Word A n → ℝ) (bit : ∀ w, g w = 0 ∨ g w = 1)
    (pos : 0 < ∑ x, μ x * g (trace F out n x)) :
    score μ (trace F out n) g (choose g) / (2 * ∑ x, μ x * g (trace F out n x)) =
      1 / 2 + (∑ x, μ x * g (trace F out n x) * (1 - g (flip (trace F out n x)))) /
        (2 * ∑ x, μ x * g (trace F out n x)) := by
  rw [← trigger m stat even g bit]
  have e : score μ (trace F out n) g g = (∑ x, μ x * g (trace F out n x)) +
      ∑ x, μ x * g (trace F out n x) * (1 - g (flip (trace F out n x))) := by
    unfold score
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rcases bit (trace F out n x) with h | h <;> rw [h] <;> ring
  rw [e]
  field_simp

end
end DeepThought.TriggerReversal
