import ShortPeriods
namespace DeepThought.SineClock
open Real DeepThought.ShortPeriods
noncomputable section

/-- Coordinates in radians on the lift of a circle of circumference 2πp. -/
def move (x : ℝ) := x + 2*π - sin x / 2

theorem lowerSlope (x y : ℝ) (h : x ≤ y) :
    (y-x)/2 ≤ move y - move x := by
  have a := abs_sin_sub_sin_le y x
  rw [abs_of_nonneg (sub_nonneg.mpr h)] at a
  unfold move
  linarith [le_abs_self (sin y - sin x)]

theorem bijective : Function.Bijective move := by
  have mono : StrictMono move := by
    intro x y h
    linarith [lowerSlope x y h.le]
  refine ⟨mono.injective,fun y => ?_⟩
  have cont : Continuous move := by unfold move; fun_prop
  let a := y - 2*π - 1
  let b := y - 2*π + 1
  have l : move a ≤ y := by unfold move; linarith [neg_one_le_sin a,show a = y-2*π-1 from rfl]
  have u : y ≤ move b := by unfold move; linarith [sin_le_one b,show b = y-2*π+1 from rfl]
  obtain ⟨x,_,eq⟩ := intermediate_value_Icc (show a ≤ b by unfold a b; linarith)
    cont.continuousOn (show y ∈ Set.Icc (move a) (move b) from ⟨l,u⟩)
  exact ⟨x,eq⟩

theorem lift (x : ℝ) (p : ℕ) :
    move (x+p*(2*π)) = move x+p*(2*π) := by
  unfold move
  rw [sin_add_nat_mul_two_pi]
  ring

theorem reduces {e : ℝ} (h : |e| ≤ 1/2) :
    |e - sin e / 2| ≤ 3/4 * |e| := by
  have pos (x : ℝ) (a : 0 ≤ x) (b : x ≤ 1/2) :
      |x - sin x / 2| ≤ 3/4 * x := by
    have c := mul_le_sin a (by linarith [pi_gt_three])
    have d : (1:ℝ)/2 ≤ 2/π := by rw [le_div_iff₀ pi_pos]; linarith [pi_lt_four]
    have l := (mul_le_mul_of_nonneg_right d a).trans c
    rw [abs_le]
    constructor <;> linarith [sin_le a]
  rcases le_total 0 e with a|a
  · rw [abs_of_nonneg a] at h
    rw [abs_of_nonneg a]
    exact pos e a h
  · rw [abs_of_nonpos a] at h
    have t := pos (-e) (by linarith) h
    rw [sin_neg,show -e - -sin e / 2 = -(e - sin e / 2) by ring,abs_neg] at t
    rwa [abs_of_nonpos a]

theorem tracks (x : ℕ → ℝ) (init : |x 0| ≤ 1/2)
    (err : ∀ n, |x (n+1) - move (x n)| ≤ 1/8) (n : ℕ) :
    |x n - n*(2*π)| ≤ 1/2 := by
  induction n with
  | zero => simpa using init
  | succ n ih =>
    let e := x n - n*(2*π)
    have t := reduces ih
    have m : move (x n) = (e - sin e / 2) + 2*π + n*(2*π) := by
      have z := lift e n
      rw [show e + n*(2*π) = x n by unfold e; ring] at z
      rw [z,move]
      ring
    have g := err n
    rw [m] at g
    push_cast
    unfold e at *
    rw [abs_le] at g t ⊢
    constructor <;> linarith

/-- The detector sees the circle, so adding a whole revolution is invisible. -/
def home (p : ℕ) (y : ℝ) := ∃ k : ℤ, |y - (k : ℝ)*p*(2*π)| < π

theorem wrapped (p : ℕ) (y : ℝ) (a : ℤ) :
    home p (y + (a : ℝ)*p*(2*π)) ↔ home p y := by
  constructor
  · rintro ⟨k,h⟩
    refine ⟨k-a,?_⟩
    push_cast
    convert h using 2
    ring
  · rintro ⟨k,h⟩
    refine ⟨k+a,?_⟩
    push_cast
    convert h using 2
    ring

theorem sector {p n : ℕ} {y : ℝ} (h : |y - n*(2*π)| < π) :
    home p y ↔ p ∣ n := by
  constructor
  · rintro ⟨k,t⟩
    have eq : (n : ℤ) = k*p := by
      rw [abs_lt] at h t
      by_contra ne
      rcases lt_or_gt_of_ne ne with l|l
      · have a : (n : ℝ) + 1 ≤ (k : ℝ)*p := by exact_mod_cast (show (n : ℤ)+1 ≤ k*p by omega)
        nlinarith [mul_le_mul_of_nonneg_right a pi_pos.le]
      · have a : (k : ℝ)*p + 1 ≤ (n : ℝ) := by exact_mod_cast (show k*(p : ℤ)+1 ≤ n by omega)
        nlinarith [mul_le_mul_of_nonneg_right a pi_pos.le]
    have dv : (p : ℤ) ∣ (n : ℤ) := ⟨k,by rw [eq,mul_comm]⟩
    exact_mod_cast dv
  · rintro ⟨k,rfl⟩
    refine ⟨k,?_⟩
    push_cast at *
    rwa [mul_comm (k : ℝ) (p : ℝ)]

theorem observed (p : ℕ) (x y : ℕ → ℝ) (init : |x 0| ≤ 1/2)
    (err : ∀ n, |x (n+1) - move (x n)| ≤ 1/8)
    (sensor : ∀ n, |y n - x n| ≤ 2) (n : ℕ) :
    home p (y n) ↔ p ∣ n := by
  have a := tracks x init err n
  have b := sensor n
  apply sector
  rw [abs_le] at a b
  rw [abs_lt]
  constructor <;> linarith [pi_gt_three]

theorem collective {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p ∧ 10 < p)
    (x y : ℕ → ℕ → ℝ) (init : ∀ p ∈ s, |x p 0| ≤ 1/2)
    (err : ∀ p ∈ s, ∀ n, |x p (n+1) - move (x p n)| ≤ 1/8)
    (sensor : ∀ p ∈ s, ∀ n, |y p n - x p n| ≤ 2) (n : ℕ) :
    (∀ p ∈ s, home p (y p n)) ↔ (∏ p ∈ s, p) ∣ n := by
  constructor
  · intro h
    have dv (p : ℕ) (hp : p ∈ s) :=
      (observed p (x p) (y p) (init p hp) (err p hp) (sensor p hp) n).mp (h p hp)
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 10)
      (combine hs (dvd_mul_right 10 n) (fun p hp => dvd_mul_of_dvd_right (dv p hp) 10))
  · intro h p hp
    apply (observed p (x p) (y p) (init p hp) (err p hp) (sensor p hp) n).mpr
    exact dvd_trans (Finset.dvd_prod_of_mem id hp) h
end
end DeepThought.SineClock
