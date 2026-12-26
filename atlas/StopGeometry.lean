import Mathlib
namespace DeepThought.StopGeometry
open Finset
noncomputable section

/- x 0 = 0. The first n strictly increasing endpoints are possible stops. -/
variable (x b : ℕ → ℝ)
def fee (i : ℕ) := (x (i+1)-x i)/(x (i+1)+x i)
def rate (n : ℕ) := ∑ i ∈ range n, fee x i
def timeUsed (n : ℕ) := ∑ i ∈ range n, b i
def heat (n : ℕ) := ∑ i ∈ range n, (x (i+1)-x i)^2/b i

theorem price_step (a z t : ℝ) (hs : 0 < z+a) (ht : 0 < t) :
    (z-a)/(z+a) + (z^2-a^2-(z-a)^2/t)/(z+a)^2 ≤ t ∧
    ((z-a)/(z+a) + (z^2-a^2-(z-a)^2/t)/(z+a)^2 = t ↔ t = (z-a)/(z+a)) := by
  have e : t - ((z-a)/(z+a) + (z^2-a^2-(z-a)^2/t)/(z+a)^2) =
      (t-(z-a)/(z+a))^2/t := by field_simp; ring
  constructor
  · rw [← sub_nonneg, e]
    exact div_nonneg (sq_nonneg _) ht.le
  · rw [eq_comm, ← sub_eq_zero, e, div_eq_zero_iff, sq_eq_zero_iff, sub_eq_zero]
    simp [ht.ne']

theorem positive (zero : x 0 = 0) (inc : StrictMono x) (i : ℕ) :
    0 < x (i+1)+x i := by
  have h := inc (Nat.lt_succ_self i)
  have j := inc.monotone (Nat.zero_le i)
  linarith

/-- Scale all durations by the proposed ratio, so the heat cap is x². -/
theorem potential (zero : x 0 = 0) (inc : StrictMono x) (n : ℕ)
    (pos : ∀ i < n, 0 < b i) (cap : ∀ j ≤ n, heat x b j ≤ x j ^ 2)
    (d : ℝ) (hd : 0 < d) (large : ∀ i < n, x (i+1)+x i ≤ d) :
    rate x n + (x n ^ 2 - heat x b n)/d^2 ≤ timeUsed b n ∧
    (rate x n + (x n ^ 2 - heat x b n)/d^2 = timeUsed b n →
      ∀ i < n, b i = fee x i) := by
  induction n generalizing d with
  | zero => simp [rate, timeUsed, heat, zero]
  | succ n ih =>
    have p := positive x zero inc n
    have ih' := ih (fun i hi => pos i (by omega)) (fun j hj => cap j (by omega))
      _ p (fun i hi => add_le_add (inc.monotone (by omega)) (inc.monotone (by omega)))
    have t := price_step (x n) (x (n+1)) (b n) p (pos n (by omega))
    have u := div_le_div_of_nonneg_left (sub_nonneg.mpr (cap (n+1) le_rfl))
      (pow_pos p 2) (pow_le_pow_left₀ p.le (large n (by omega)) 2)
    have e : heat x b (n+1) = heat x b n + (x (n+1)-x n)^2/b n := sum_range_succ _ _
    have eq : (x (n+1)^2-heat x b (n+1))/(x (n+1)+x n)^2 =
        (x n^2-heat x b n)/(x (n+1)+x n)^2 +
        (x (n+1)^2-x n^2-(x (n+1)-x n)^2/b n)/(x (n+1)+x n)^2 := by
      rw [e, ← add_div]
      ring
    rw [show rate x (n+1) = rate x n + fee x n from sum_range_succ _ _,
        show timeUsed b (n+1) = timeUsed b n + b n from sum_range_succ _ _]
    unfold fee
    constructor
    · linarith only [ih'.1, t.1, u, eq]
    · intro sat i hi
      by_cases h : i = n
      · subst i
        exact t.2.mp (by linarith only [ih'.1, t.1, u, eq, sat])
      · exact ih'.2 (by linarith only [ih'.1, t.1, u, eq, sat]) i (by omega)

theorem normalized (zero : x 0 = 0) (inc : StrictMono x) (n : ℕ)
    (pos : ∀ i < n, 0 < b i) (cap : ∀ j ≤ n, heat x b j ≤ x j ^ 2) :
    rate x n ≤ timeUsed b n ∧
      (timeUsed b n = rate x n → ∀ i < n, b i = fee x i) := by
  have t := potential x b zero inc n pos cap _ (positive x zero inc n)
    (fun i hi => add_le_add (inc.monotone (by omega)) (inc.monotone (by omega)))
  have z := div_nonneg (sub_nonneg.mpr (cap n le_rfl)) (sq_nonneg (x (n+1)+x n))
  exact ⟨by linarith [t.1], fun h => t.2 (by linarith [t.1])⟩

theorem realizes (zero : x 0 = 0) (inc : StrictMono x) (n : ℕ) :
    heat x (fee x) n = x n ^ 2 := by
  induction n with
  | zero => simp [heat, zero]
  | succ n ih =>
    have p := positive x zero inc n
    have q := sub_pos.mpr (inc (Nat.lt_succ_self n))
    unfold heat at *
    rw [sum_range_succ, ih]
    unfold fee
    field_simp
    ring

def feasible (n : ℕ) (r : ℝ) :=
  (∀ i < n, 0 < b i) ∧ timeUsed b n ≤ 1 ∧ ∀ j ≤ n, heat x b j ≤ r * x j ^ 2

theorem scaled (n : ℕ) (r : ℝ) (hr : 0 < r) (f : feasible x b n r) :
    (∀ i < n, 0 < r*b i) ∧ timeUsed (fun i => r*b i) n ≤ r ∧
    ∀ j ≤ n, heat x (fun i => r*b i) j ≤ x j ^ 2 := by
  refine ⟨fun i hi => mul_pos hr (f.1 i hi), ?_, ?_⟩
  · unfold timeUsed
    rw [← mul_sum]
    exact mul_le_of_le_one_right hr.le f.2.1
  · intro j hj
    have e : heat x (fun i => r*b i) j = heat x b j/r := by
      unfold heat
      rw [sum_div]
      apply sum_congr rfl
      intros
      ring
    rw [e, div_le_iff₀ hr, mul_comm]
    exact f.2.2 j hj

theorem exact (zero : x 0 = 0) (inc : StrictMono x) (n : ℕ) (r : ℝ) (hr : 0 < r) :
    (∃ w, feasible x w n r) ↔ rate x n ≤ r := by
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨p, h, t⟩ := scaled x w n r hr hw
    exact (normalized x _ zero inc n p t).1.trans h
  · intro h
    refine ⟨fun i => fee x i/r, fun i _ => div_pos (div_pos
      (sub_pos.mpr (inc (Nat.lt_succ_self i))) (positive x zero inc i)) hr, ?_, ?_⟩
    · unfold timeUsed
      rw [← sum_div, div_le_iff₀ hr, one_mul]
      exact h
    · intro j _
      rw [← realizes x zero inc j]
      unfold heat
      rw [mul_sum]
      apply le_of_eq
      apply sum_congr rfl
      intro i _
      rw [div_div_eq_mul_div]
      ring

theorem unique (zero : x 0 = 0) (inc : StrictMono x) (n : ℕ)
    (hr : 0 < rate x n) (f : feasible x b n (rate x n)) :
    ∀ i < n, b i = fee x i/rate x n := by
  obtain ⟨p, h, t⟩ := scaled x b n _ hr f
  have u := normalized x _ zero inc n p t
  intro i hi
  rw [eq_div_iff hr.ne', mul_comm]
  exact u.2 (le_antisymm h u.1) i hi

theorem rate_pos (zero : x 0 = 0) (inc : StrictMono x) (n : ℕ) (hn : 0 < n) :
    0 < rate x n := by
  exact sum_pos (fun i _ => div_pos (sub_pos.mpr (inc (Nat.lt_succ_self i)))
    (positive x zero inc i)) (nonempty_range_iff.mpr hn.ne')

def splitFee (a b t : ℝ) := (t-a)/(t+a) + (b-t)/(b+t)

theorem midpoint (a b g t : ℝ) (ha : 0 < a) (hab : a < b)
    (hg : 0 < g) (mid : g^2 = a*b) (ht : 0 < t) :
    splitFee a b t ≤ splitFee a b g ∧
    (splitFee a b t = splitFee a b g ↔ t = g) := by
  have hb := ha.trans hab
  have id : splitFee a b g - splitFee a b t =
      (2*(b-a)*g/((g+a)*(b+g)*(t+a)*(b+t))) * (t-g)^2 := by
    unfold splitFee
    field_simp
    ring_nf
    grind
  have hp : 0 < 2*(b-a)*g/((g+a)*(b+g)*(t+a)*(b+t)) := by
    have := sub_pos.mpr hab
    positivity
  constructor
  · rw [← sub_nonneg, id]
    exact mul_nonneg hp.le (sq_nonneg _)
  · rw [eq_comm, ← sub_eq_zero, id, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero]
    simp [hp.ne']

/-- Exact rational evaluation of the rate for a list of increasing stops. -/
def listRate (a : ℚ) : List ℚ → ℚ
  | [] => 0
  | z :: zs => (z-a)/(z+a) + listRate z zs

def bitCost (a b c d : Bool) : ℚ :=
  let stops : List (ℚ × Bool) := [(1,true),(10,a),(20,b),(40,c),(400,d)]
  let group := fun v => (stops.filter (fun e => e.2 == v)).map Prod.fst
  max (listRate 0 (group true)) (listRate 0 (group false))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
theorem extreme_bit : ∀ a b c d : Bool,
    800/401 ≤ bitCost a b c d ∧
    (bitCost a b c d = 800/401 ↔ a = false ∧ b = false ∧ c = false ∧ d = true) := by
  intro a b c d
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [bitCost, listRate, max_def]

theorem threshold_bit :
    min (min (bitCost false false false false) (bitCost true false false false))
      (min (bitCost true true false false) (bitCost true true true false)) = 71/33 := by
  norm_num [bitCost, listRate, max_def, min_def]

end
end DeepThought.StopGeometry
