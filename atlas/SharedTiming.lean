import Mathlib

namespace DeepThought.SharedTiming

-- Each active stage stores a bit and has a selected tap. These are
-- in order down the delay line, oldest lag first. Zero stages bypass it.
abbrev Stage := Bool × Bool

def pass (b d : Bool) : List Stage → List Stage × Bool
  | [] => ([], d)
  | (a,p)::ps =>
    let y := pass b p ps
    ((a, d ^^ (a && b))::y.1, y.2)

def undo (b z : Bool) : List Stage → List Stage × Bool
  | [] => ([], z)
  | (a,q)::qs =>
    let y := undo b z qs
    ((a, y.2)::y.1, q ^^ (a && b))

theorem inverse (b d : Bool) (ps : List Stage) :
    undo b (pass b d ps).2 (pass b d ps).1 = (ps,d) := by
  induction ps generalizing d with
  | nil => rfl
  | cons h ps ih =>
    obtain ⟨a,p⟩ := h
    simp only [pass, undo, ih]
    cases d <;> cases a <;> cases b <;> rfl

theorem forward (b z : Bool) (qs : List Stage) :
    pass b (undo b z qs).2 (undo b z qs).1 = (qs,z) := by
  induction qs generalizing z with
  | nil => rfl
  | cons h qs ih =>
    obtain ⟨a,q⟩ := h
    simp only [undo, pass, ih]
    cases a <;> cases b <;> cases q <;> rfl

-- At the unmatched maintenance state the two banks swap and a single
-- selected switch flips. The address is retained.
structure Banks (m : ℕ) where
  taps : Fin (2*m+1) → Bool
  live : Fin m → Bool × Bool
  spare : Fin m → Bool × Bool

def edit {m : ℕ} (i : Fin (2*m+1)) (s : Banks m) : Banks m :=
  ⟨fun j => if j = i then !(s.taps j) else s.taps j, s.spare, s.live⟩

theorem reversible_edit {m : ℕ} (i : Fin (2*m+1)) (s : Banks m) :
    edit i (edit i s) = s := by
  cases s
  simp [edit, funext_iff]
  intro x
  by_cases e : x = i <;> simp [e]

-- A turn is reversible even when the observer discards the height change.
theorem motor_step (c old new : ℤ) :
    c + (new-old) + (old-new) = c := by omega

def up (q : ℚ) := 1/10 + 3/10 * (1-q)
def down (q : ℚ) := 3/20 + 9/20 * q
def weight (q U V : ℚ) := up q * U - down q * V
def clock (q U V : ℚ) := 3/10 * (1-q) * U - 9/20 * q * V

theorem rates :
    up (1/2) = 1/4 ∧ down (1/2) = 3/8 ∧
    up (1/4) = 13/40 ∧ down (1/4) = 21/80 ∧
    up (1/4) / down (1/4) = 26/21 := by
  norm_num [up,down]

-- U and V indicate free upward and downward moves.
theorem unaligned (U V : ℚ) :
    clock (1/2) U V = 3/5 * weight (1/2) U V := by
  unfold clock weight up down
  ring

theorem aligned (U V : ℚ) :
    clock (1/4) U V - 3/5 * weight (1/4) U V = 3/100 * U + 9/200 * V ∧
    clock (1/4) U V - 9/13 * weight (1/4) U V = 9/130 * V := by
  unfold clock weight up down
  constructor <;> ring

theorem clock_window (U V : ℚ) (hv : 0 ≤ V)
    (u : U ≤ 1) (v : V ≤ 1) (room : 1 ≤ U+V) :
    3/100 ≤ clock (1/4) U V - 3/5 * weight (1/4) U V ∧
    clock (1/4) U V - 3/5 * weight (1/4) U V ≤ 3/40 := by
  rw [(aligned U V).1]
  constructor <;> linarith

theorem aggregate (U V W Z : ℚ)
    (balance : weight (1/4) U V + weight (1/2) W Z = 0) :
    clock (1/4) U V + clock (1/2) W Z =
      9/130 * V + 6/65 * weight (1/4) U V := by
  linarith [(aligned U V).2, unaligned W Z]

noncomputable section
open Real

-- Fair survival for a block that cannot yet reach the upper cap.
-- The floor holds with the ordinary 3/8 plus 9/40. The missing 3/20
-- ends the episode.
def survive : ℕ → ℕ → ℝ
  | 0, _ => 1
  | t+1, 0 => 1/4 * survive t 1 + (3/8 + 9/40) * survive t 0
  | t+1, n+1 =>
      1/4 * survive t (n+2) + 3/8 * survive t (n+1) + 3/8 * survive t n

def R : ℝ := √(3/2)
def lam : ℝ := 3/8 + R/2
def g : ℝ := (R/4) / lam
def theta : ℝ := (9/40) / (R/4)

def tilted : ℕ → ℕ → ℝ
  | 0, n => (R^n)⁻¹
  | t+1, 0 => g * tilted t 1 + (3/8 / lam + theta * g) * tilted t 0
  | t+1, n+1 =>
      g * tilted t (n+2) + (3/8 / lam) * tilted t (n+1) + g * tilted t n

theorem tilt_constants :
    1 < R ∧ R^2 = 3/2 ∧ 0 < lam ∧ 0 < theta ∧ theta < 1 := by
  have h : 1 < R := by
    have a : R^2 = 3/2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3/2)
    have b : 0 ≤ R := Real.sqrt_nonneg _
    nlinarith
  have p : 0 < R := by linarith
  exact ⟨h, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3/2),
    by unfold lam; positivity, by unfold theta; positivity,
    by unfold theta; rw [div_lt_one (by positivity)]; linarith⟩

theorem tilt_links :
    lam*g = R/4 ∧ lam*(3/8 / lam) = 3/8 ∧
    lam*theta*g = 9/40 ∧ lam*g*R = 3/8 ∧ 2*g + 3/8 / lam = 1 := by
  obtain ⟨h, hs, hl, _, _⟩ := tilt_constants
  have p : 0 < R := by linarith
  have a : lam*g = R/4 := by unfold g; field_simp
  have b : lam * (3/8 / lam) = 3/8 := by field_simp
  refine ⟨a, b, ?_, ?_, ?_⟩
  · rw [mul_right_comm, a]
    unfold theta
    field_simp
  · rw [a]; nlinarith
  · apply mul_left_cancel₀ hl.ne'
    rw [mul_add, mul_left_comm, a, b, mul_one]
    unfold lam
    ring

theorem conjugate (t n : ℕ) :
    survive t n = lam^t * R^n * tilted t n := by
  obtain ⟨h, _, hl, _, _⟩ := tilt_constants
  have p : 0 < R := by linarith
  obtain ⟨a,b,c,d,_⟩ := tilt_links
  induction t generalizing n with
  | zero => simp [survive,tilted, (pow_pos p n).ne']
  | succ t ih =>
    cases n with
    | zero =>
      simp only [survive, tilted, ih, pow_zero, pow_succ]
      linear_combination
        -lam^t * tilted t 1 * a - lam^t * tilted t 0 * b - lam^t * tilted t 0 * c
    | succ n =>
      simp only [survive, tilted, ih, pow_succ]
      linear_combination
        -lam^t * R^n * R * tilted t (n+2) * a -
        lam^t * R^n * R * tilted t (n+1) * b -
        lam^t * R^n * tilted t n * d

theorem separation :
    49/50 < lam ∧ lam < 1 ∧ 2 < (26/21:ℝ)^4 * lam ∧ (26/21:ℝ)^4 < 4 := by
  obtain ⟨h,hs,_,_,_⟩ := tilt_constants
  have lo : 121/100 < R := by nlinarith
  have hi : R < 5/4 := by nlinarith
  unfold lam
  refine ⟨by linarith, by linarith, by linarith, by norm_num⟩

end

-- Use the very same selected reader as the feedback of a reversible clock.
def tick (f : List Bool → Bool) : List Bool → List Bool
  | [] => []
  | a::w => w ++ [a ^^ f w]

def back (f : List Bool → Bool) (y : List Bool) : List Bool :=
  match y.reverse with
  | [] => []
  | a::w => (a ^^ f w.reverse) :: w.reverse

theorem tick_inverse (f : List Bool → Bool) (y : List Bool) :
    back f (tick f y) = y := by
  cases y with
  | nil => rfl
  | cons a w =>
    simp [tick,back]

theorem back_inverse (f : List Bool → Bool) (y : List Bool) :
    tick f (back f y) = y := by
  unfold back
  generalize eq : y.reverse = s
  have e := congrArg List.reverse eq
  rw [List.reverse_reverse] at e
  rw [e]
  cases s with
  | nil => rfl
  | cons a w =>
    simp [tick]

-- The current of an episode has a boundary correction at entry and
-- a floor occupancy of 1/s per mature episode, s = 3/20.
theorem current_formula (U V W Z T S H : ℚ)
    (balance : weight (1/4) U V + weight (1/2) W Z = 0)
    (floor_time : 3/20*(T-V) = S)
    (entry : weight (1/4) U V = -H) :
    clock (1/4) U V + clock (1/2) W Z =
      9/130 * (T - 20/3*S) - 6/65 * H := by
  rw [aggregate _ _ _ _ balance, entry]
  linarith

theorem cycle_margin (N L C dn Y : ℚ) (hN : 0 ≤ N) (hL : L ≤ N)
    (height : -L ≤ dn) (count : Y = C - 3/5*dn) (typical : 2*N ≤ Y) :
    N ≤ C := by linarith

-- A height capacity of four times the lag budget separates the two
-- streams even after paying for a full 2^(m+1)-step clock orbit.
theorem rate_margins :
    (2:ℚ) < (26/21)^4 ∧ (26/21:ℚ)^4 < 4 ∧ (26/21:ℚ)^3 < 2 := by norm_num

end DeepThought.SharedTiming
