import Mathlib
namespace DeepThought.CausalBudget
open Finset
noncomputable section

/-- A block of transfers with total absolute change L and time share b
pays at least L²/b, even under arbitrary subdivision. -/
theorem block {I : Type*} (s : Finset I) (x w : I → ℝ) (b L : ℝ)
    (pos : ∀ i ∈ s, 0 < w i) (hb : 0 < b) (budget : ∑ i ∈ s, w i = b)
    (movement : ∑ i ∈ s, |x i| = L) :
    L^2/b ≤ ∑ i ∈ s, (x i)^2 / w i := by
  have h : 0 ≤ ∑ i ∈ s, (x i ^ 2 / w i - 2*(L/b)*|x i| + (L/b)^2*w i) := by
    apply sum_nonneg
    intro i hi
    have hw := pos i hi
    have e : x i ^ 2 / w i - 2*(L/b)*|x i| + (L/b)^2*w i =
        (|x i| - (L/b)*w i)^2 / w i := by
      rw [sub_sq, sq_abs]
      field_simp
    rw [e]
    exact div_nonneg (sq_nonneg _) hw.le
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, movement, budget] at h
  have e : 2*(L/b)*L - (L/b)^2*b = L^2/b := by field_simp; ring
  linarith

/-- The first block has length one. Later blocks double cumulative length.
The cost ratio is relative to the optimum for the current stopping point. -/
def ratio (b : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1 / b 0
  | n+1 => (ratio b n + 1 / b (n+1)) / 4

def spent (b : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range (n+1), b i

theorem spent_step (b : ℕ → ℝ) (n : ℕ) :
    spent b (n+1) = spent b n + b (n+1) := sum_range_succ _ _

theorem relative_cost (b : ℕ → ℝ) (n : ℕ) :
    ratio b n * 4^n = 1/b 0 + ∑ i ∈ range n, (4:ℝ)^i / b (i+1) := by
  induction n with
  | zero => simp [ratio]
  | succ n ih =>
    rw [ratio, pow_succ, sum_range_succ, ← add_assoc, ← ih]
    ring

theorem tangent (a : ℝ) (ha : 0 < a) : 6 ≤ 9*a + 1/a := by
  rw [← sub_le_iff_le_add', le_div_iff₀ ha]
  nlinarith [sq_nonneg (3*a-1)]

theorem invariant (b : ℕ → ℝ) (r : ℝ) (hr : 0 < r) (n : ℕ)
    (pos : ∀ i ≤ n, 0 < b i) (limit : ∀ i ≤ n, ratio b i ≤ r) :
    13 + 3*(n:ℝ) ≤ 9*r*spent b n + 4*(ratio b n/r) := by
  induction n with
  | zero =>
    have hb := pos 0 le_rfl
    have e := limit 0 le_rfl
    rw [ratio, div_le_iff₀ hb] at e
    simp [spent, ratio]
    field_simp
    nlinarith [mul_nonneg (show 0 ≤ r*b 0-1 by linarith)
      (show 0 ≤ 9*(r*b 0)-4 by linarith)]
  | succ n ih =>
    have a := ih (fun i hi => pos i (by omega)) (fun i hi => limit i (by omega))
    have c : ratio b n/r ≤ 1 := (div_le_iff₀ hr).mpr (by simpa using limit n (by omega))
    have t := tangent (b (n+1)*r) (mul_pos (pos _ le_rfl) hr)
    rw [spent_step, ratio, Nat.cast_succ]
    rw [show 4 * ((ratio b n + 1 / b (n+1)) / 4 / r) = ratio b n/r + 1/(b (n+1)*r) by ring]
    linarith

def rate (n : ℕ) : ℝ := 1+(n:ℝ)/3

theorem lower (b : ℕ → ℝ) (r : ℝ) (n : ℕ)
    (pos : ∀ i ≤ n, 0 < b i) (budget : spent b n ≤ 1)
    (limit : ∀ i ≤ n, ratio b i ≤ r) : rate n ≤ r := by
  have hr := lt_of_lt_of_le (show 0 < ratio b 0 by
    rw [ratio]; exact one_div_pos.mpr (pos 0 (by omega))) (limit _ (by omega))
  have h := invariant b r hr n pos limit
  have t : ratio b n/r ≤ 1 := (div_le_iff₀ hr).mpr (by simpa using limit n le_rfl)
  unfold rate
  linarith [mul_le_mul_of_nonneg_left budget hr.le]

def plan (n i : ℕ) : ℝ := if i = 0 then 1/rate n else 1/(3*rate n)

theorem reaches (n : ℕ) :
    (∀ i, 0 < plan n i) ∧ spent (plan n) n = 1 ∧ ∀ i, ratio (plan n) i = rate n := by
  have hr : 0 < rate n := by unfold rate; positivity
  refine ⟨fun i => ?_, ?_, ?_⟩
  · unfold plan
    split <;> positivity
  · unfold spent
    rw [sum_range_succ']
    simp [plan]
    field_simp
    unfold rate
    ring
  · intro i
    induction i with
    | zero => simp [ratio, plan]
    | succ i ih =>
      rw [ratio, ih]
      simp [plan]
      ring

theorem exact_rate (n : ℕ) (r : ℝ) :
    (∃ b : ℕ → ℝ, (∀ i ≤ n, 0 < b i) ∧ spent b n ≤ 1 ∧
      ∀ i ≤ n, ratio b i ≤ r) ↔ rate n ≤ r := by
  constructor
  · rintro ⟨b, hp, hs, he⟩
    exact lower b r n hp hs he
  · intro h
    obtain ⟨hp, hs, he⟩ := reaches n
    exact ⟨plan n, fun i _ => hp i, hs.le, fun i _ => (he i).le.trans h⟩

theorem no_uniform_bound (r : ℝ) :
    ∃ n : ℕ, ¬ ∃ b : ℕ → ℝ, (∀ i ≤ n, 0 < b i) ∧ spent b n ≤ 1 ∧
      ∀ i ≤ n, ratio b i ≤ r := by
  obtain ⟨n, hn⟩ := exists_nat_gt (3*r)
  refine ⟨n, ?_⟩
  rw [exact_rate]
  unfold rate
  linarith

theorem local_price (x t p : ℝ) (ht : 0 < t) (hp : 0 < p) :
    2*p*|x| ≤ x^2/t + p^2*t ∧
    (2*p*|x| = x^2/t + p^2*t ↔ t = |x|/p) := by
  have h : x^2/t + p^2*t - 2*p*|x| = (|x|-p*t)^2/t := by
    rw [sub_sq, sq_abs]
    field_simp
    ring
  constructor
  · exact sub_nonneg.mp (h.symm ▸ div_nonneg (sq_nonneg _) ht.le)
  · rw [eq_comm, ← sub_eq_zero, h, div_eq_zero_iff, sq_eq_zero_iff, sub_eq_zero,
      eq_div_iff hp.ne']
    rw [mul_comm p t, eq_comm (a := |x|)]
    simp [ht.ne']

/-- Skipping possible stops cannot make a given number of successive
doublings cheaper. a is old length divided by new length, s is the new
block share times the claimed ratio, y is cost ratio divided by that cap. -/
theorem sparse_step (a s y z : ℝ) (ha : 0 ≤ a) (half : a ≤ 1/2)
    (hs : 0 < s) (hy : y ≤ 1) (step : a^2*y + (1-a)^2/s ≤ z) :
    3 + 4*y ≤ 9*s + 4*z := by
  have h : 12*(1-a) ≤ 9*s + 4*((1-a)^2/s) := by
    field_simp
    nlinarith [sq_nonneg (3*s-2*(1-a))]
  have t : 0 ≤ 1-a^2 := by nlinarith
  nlinarith [mul_nonneg t (sub_nonneg.mpr hy),
    mul_nonneg (show 0 ≤ 1-2*a by linarith) (show 0 ≤ 5-2*a by linarith)]

theorem sparse_lower (s y : ℕ → ℝ) (n : ℕ)
    (pos : ∀ i ≤ n, 0 < s i) (limit : ∀ i ≤ n, y i ≤ 1)
    (first : 1/s 0 ≤ y 0)
    (step : ∀ i < n, ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1/2 ∧
      a^2*y i + (1-a)^2/s (i+1) ≤ y (i+1)) :
    rate n ≤ spent s n := by
  suffices aux : ∀ j ≤ n, 13 + 3*(j:ℝ) ≤ 9*spent s j + 4*y j by
    unfold rate
    linarith [aux n le_rfl, limit n le_rfl]
  intro j
  induction j with
  | zero =>
    intro _
    have h := pos 0 (by omega)
    have u : 1 ≤ s 0 := by
      have v := (div_le_iff₀ h).mp (first.trans (limit 0 (by omega)))
      simpa using v
    have t : 13 ≤ 9*s 0 + 4*(1/s 0) := by
      field_simp
      nlinarith [mul_nonneg (sub_nonneg.mpr u) (show 0 ≤ 9*s 0-4 by linarith)]
    simp [spent]
    linarith
  | succ j ih =>
    intro hj
    obtain ⟨a, p, q, e⟩ := step j hj
    have u := sparse_step _ _ _ _ p q (pos _ hj) (limit j (by omega)) e
    rw [spent_step, Nat.cast_succ]
    linarith [ih (by omega)]

/-- For q possible advance messages, partition N ordered endpoints.
Each nonempty class of size j requires at least rate (j-1) by sparse_lower.
Consecutive classes achieve that bound via reaches after length rescaling. -/
theorem message_capacity (N q l : ℕ) (hl : 0 < l) :
    (∃ f : Fin N → Fin q, ∀ j, (univ.filter (fun i => f i = j)).card ≤ l)
      ↔ N ≤ q*l := by
  constructor
  · rintro ⟨f, h⟩
    have t := sum_le_sum (s := univ) (fun j _ => h j)
    simpa [sum_card_fiberwise_eq_card_filter, mul_comm] using t
  · intro h
    let f : Fin N → Fin q := fun i => ⟨i.val / l, (Nat.div_lt_iff_lt_mul hl).mpr
      (lt_of_lt_of_le i.isLt h)⟩
    refine ⟨f, fun j => ?_⟩
    let S := univ.filter (fun i => f i = j)
    let g : S → Fin l := fun i => ⟨i.val.val % l, Nat.mod_lt _ hl⟩
    have inj : Function.Injective g := by
      intro i k e
      have a : i.val.val / l = j.val := congrArg Fin.val (mem_filter.mp i.property).2
      have b : k.val.val / l = j.val := congrArg Fin.val (mem_filter.mp k.property).2
      have c : i.val.val % l = k.val.val % l := congrArg Fin.val e
      apply Subtype.ext
      apply Fin.ext
      have u := Nat.mod_add_div i.val.val l
      have v := Nat.mod_add_div k.val.val l
      rw [a, c] at u
      rw [b] at v
      exact u.symm.trans v
    simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective g inj

end
end DeepThought.CausalBudget
