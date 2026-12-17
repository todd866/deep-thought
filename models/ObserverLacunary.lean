import ObserverBinary

noncomputable section
namespace DeepThought.ObserverLacunary
open Real

def wave : List ℝ → ℝ → ℝ
  | [], _ => 0
  | a :: xs, t => a * sin t + wave xs (2*t)

def alternating : List ℝ → ℝ
  | [] => 0
  | a :: xs => |a| + alternating xs.tail
termination_by xs => xs.length
decreasing_by simp

theorem periodic (xs : List ℝ) (t : ℝ) : wave xs (t+2*π) = wave xs t := by
  induction xs generalizing t with
  | nil => rfl
  | cons a xs ih =>
    rw [wave, wave, sin_add_two_pi, show 2*(t+2*π) = 2*t+2*π+2*π by ring, ih, ih]

theorem peel (a D : ℝ) (xs : List ℝ) (h : ∀ t, wave (a::xs) t ≤ D) (t : ℝ) :
    |a*sin t| + wave xs (2*t) ≤ D := by
  have u := h t
  have v := h (t+π)
  rw [wave] at u
  rw [wave, sin_add_pi, mul_add, periodic] at v
  rcases le_total 0 (a*sin t) with l|l
  · rwa [abs_of_nonneg l]
  · rw [abs_of_nonpos l]; linarith

theorem dropHead (xs : List ℝ) (D : ℝ) (h : ∀ t, wave xs t ≤ D) :
    ∀ t, wave xs.tail t ≤ D := by
  cases xs with
  | nil => exact h
  | cons a xs =>
    intro t
    have p := peel a D xs h (t/2)
    rw [show 2*(t/2) = t by ring] at p
    simp only [List.tail_cons]
    linarith [abs_nonneg (a*sin (t/2))]

theorem pairStep (a b D : ℝ) (xs : List ℝ) (h : ∀ t, wave (a::b::xs) t ≤ D) :
    ∀ t, wave xs t ≤ D - |a|/2 := by
  intro t
  let u := t/4
  have p := peel a D (b::xs) h u
  have q := peel a D (b::xs) h (u+π/2)
  rw [wave, show 2*(2*u) = t by unfold u; ring, abs_mul] at p
  rw [sin_add_pi_div_two, abs_mul, wave, show 2*(u+π/2) = 2*u+π by ring,
      sin_add_pi, show 2*(2*u+π) = t+2*π by unfold u; ring, periodic] at q
  have s : 1 ≤ |sin u| + |cos u| := by
    nlinarith [sin_sq_add_cos_sq u, sq_abs (sin u), sq_abs (cos u),
      mul_nonneg (abs_nonneg (sin u)) (abs_nonneg (cos u)),
      abs_nonneg (sin u), abs_nonneg (cos u)]
  linarith [mul_le_mul_of_nonneg_left s (abs_nonneg a)]

theorem parity (xs : List ℝ) (D : ℝ) (h : ∀ t, wave xs t ≤ D) :
    alternating xs ≤ 2*D := by
  match xs with
  | [] => have p := h 0; rw [wave] at p; rw [alternating]; linarith
  | [a] =>
    have p := peel a D [] h (π/2)
    simp [wave] at p
    simp [alternating]; linarith [abs_nonneg a]
  | a::b::xs =>
    simp only [alternating, List.tail_cons]
    linarith [parity xs (D-|a|/2) (pairStep a b D xs h)]

theorem split (xs : List ℝ) :
    (xs.map abs).sum = alternating xs + alternating xs.tail := by
  induction xs with
  | nil => simp [alternating]
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, alternating, List.tail_cons]
    linarith

theorem lower (xs : List ℝ) (D : ℝ) (h : ∀ t, |sin t * wave xs (4*t)| ≤ D) :
    (xs.map abs).sum ≤ 8*D := by
  have ub : ∀ t, wave xs t ≤ 2*D := by
    intro t
    let u := t/4
    have p := h u
    have q := h (u+π/2)
    rw [abs_mul, show 4*u = t by unfold u; ring] at p
    rw [abs_mul, sin_add_pi_div_two, show 4*(u+π/2) = t+2*π by unfold u; ring, periodic] at q
    have s : 1 ≤ |sin u| + |cos u| := by
      nlinarith [sin_sq_add_cos_sq u, sq_abs (sin u), sq_abs (cos u),
        mul_nonneg (abs_nonneg (sin u)) (abs_nonneg (cos u)),
        abs_nonneg (sin u), abs_nonneg (cos u)]
    linarith [mul_le_mul_of_nonneg_right s (abs_nonneg (wave xs t)), le_abs_self (wave xs t)]
  rw [split]
  linarith [parity xs (2*D) ub, parity xs.tail (2*D) (dropHead xs _ ub)]

end DeepThought.ObserverLacunary
