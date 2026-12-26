import Mathlib

namespace DeepThought.SharedArrow

-- A pair is the two ends of an unoriented exchange, not a stored sign.
abbrev Pair := Option Bool × Option Bool
def side (p : Pair) (s : Bool) := if s then p.2 else p.1
abbrev Mark (s : Bool) := {p : Pair // side p s ≠ none ∧ side p (!s) = none}
abbrev Shared (s t : Bool) := {p : Pair // side p s ≠ none ∧ side p t ≠ none}

theorem mark_count (s : Bool) : Fintype.card (Mark s) = 2 := by
  cases s <;> decide

theorem shared_count (s t : Bool) :
    Fintype.card (Shared s t) = if s = t then 6 else 4 := by
  cases s <;> cases t <;> decide

theorem direction_unique (s t : Bool) (p : Mark s) (q : Mark t)
    (h : p.val = q.val) : s = t := by
  by_contra ne
  have e : t = !s := by cases s <;> cases t <;> simp_all
  exact q.property.1 (by rw [← h,e]; exact p.property.2)

variable {V E : Type} (a b : E → V) (tw : E → Bool) (m : ℕ)
def agrees (s : V → Bool) (e : E) := s (a e) = xor (s (b e)) (tw e)
instance (s : V → Bool) (e : E) : Decidable (agrees a b tw s e) := by
  unfold agrees
  infer_instance

abbrev History (s : V → Bool) :=
  ((v : V) → Mark (s v)) × ((e : E) → Fin m → Shared (s (a e)) (xor (s (b e)) (tw e)))

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
def weight (s : V → Bool) := Fintype.card (History a b tw m s)

theorem count (s : V → Bool) :
    weight a b tw m s = 2 ^ Fintype.card V *
    ∏ e, (if agrees a b tw s e then 6 else 4) ^ m := by
  simp [weight,History,Fintype.card_pi,mark_count,shared_count,agrees]

theorem reversal (s : V → Bool) :
    weight a b tw m (fun v => !(s v)) = weight a b tw m s := by
  have eq (e : E) : agrees a b tw (fun v => !(s v)) e ↔ agrees a b tw s e := by
    simp only [agrees]
    cases s (a e) <;> cases s (b e) <;> cases tw e <;> decide
  simp only [count, eq]

-- Each observer may rename its own ends. The edge comparisons must
-- transform too. No background global convention is needed for the count.
def relabel (r : V → Bool) (e : E) := xor (tw e) (xor (r (a e)) (r (b e)))

theorem invariant (s r : V → Bool) :
    weight a b (relabel a b tw r) m (fun v => xor (s v) (r v)) =
      weight a b tw m s := by
  have eq (e : E) : agrees a b (relabel a b tw r) (fun v => xor (s v) (r v)) e ↔
      agrees a b tw s e := by
    simp only [agrees,relabel]
    cases s (a e) <;> cases s (b e) <;> cases tw e <;>
      cases r (a e) <;> cases r (b e) <;> decide
  simp only [count, eq]

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem coherent_iff (s : V → Bool) :
    (∀ e, agrees a b tw s e) ↔ relabel a b tw s = fun _ => false := by
  rw [funext_iff]
  apply forall_congr'
  intro e
  unfold agrees relabel
  cases s (a e) <;> cases s (b e) <;> cases tw e <;> decide

theorem frustrated (x y z : Bool) :
    ¬ (x = y ∧ y = z ∧ z = !x) := by
  cases x <;> cases y <;> cases z <;> decide

-- The unnormalised Ising form uses the edge agreement odds exp(2 K).
theorem ising_odds (s : V → Bool) :
    (weight a b tw m s : ℚ) = 2 ^ Fintype.card V * (4 ^ m) ^ Fintype.card E *
      ∏ e, (if agrees a b tw s e then ((3:ℚ) / 2) ^ m else 1) := by
  have one (e : E) : (if agrees a b tw s e then 6 else 4 : ℚ) ^ m =
      4 ^ m * (if agrees a b tw s e then ((3:ℚ) / 2) ^ m else 1) := by
    by_cases h : agrees a b tw s e
    · simp only [ite_eq_left h,← mul_pow]; norm_num
    · simp [h]
  rw [count]
  push_cast
  simp only [one, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, mul_assoc]

-- If an edge can independently choose either comparison of its ends,
-- marginalising these choices leaves every vertex labelling equally likely.
theorem unconstrained (s : V → Bool) :
    ∑ t : E → Bool, weight a b t m s =
      2 ^ Fintype.card V * (6 ^ m + 4 ^ m) ^ Fintype.card E := by
  let g := fun e : E => fun c : Bool => (if s (a e) = xor (s (b e)) c then 6 else 4 : ℕ) ^ m
  have eq (e : E) : ∑ c, g e c = 6 ^ m + 4 ^ m := by
    rw [Fintype.sum_bool]
    simp only [g]
    cases s (a e) <;> cases s (b e) <;> simp [add_comm]
  simp only [count,← Finset.mul_sum]
  change 2 ^ Fintype.card V * (∑ t : E → Bool, ∏ e, g e (t e)) = _
  rw [← Fintype.prod_sum g]
  simp only [eq, Finset.prod_const, Finset.card_univ]

-- For a consistent comparison field, expressing signs relative to
-- any compatible frame transports the entire weight to the untwisted law.
theorem flat_weight (s r : V → Bool) (h : ∀ e, agrees a b tw r e) :
    weight a b (fun _ => false) m (fun v => xor (s v) (r v)) =
      weight a b tw m s := by
  rw [← (coherent_iff a b tw r).mp h]
  exact invariant a b tw m s r

-- Bound the coupling without a floating point logarithm. The twelfth
-- power of 3/2 is very close to the seventh power of 2.
theorem log_bounds : 0.4054 < Real.log (3/2) ∧ Real.log (3/2) < 0.4055 := by
  let x : ℝ := (3/2)^12 / 2^7
  have hx : 0 < x := by unfold x; positivity
  have lo := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  have hi := Real.log_le_sub_one_of_pos hx
  have step : Real.log x = 12 * Real.log (3/2) - 7 * Real.log 2 := by
    unfold x
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    norm_num
  rw [Real.log_inv,step] at lo
  rw [step] at hi
  norm_num [x] at lo hi
  constructor <;> linarith [Real.log_two_gt_d9,Real.log_two_lt_d9]

theorem square_disordered_comparison : Real.log (3/2) < Real.log (1 + Real.sqrt 2) / 2 := by
  have rt := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have h : ((3:ℝ)/2)^2 < 1 + Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have l := Real.log_lt_log (by positivity) h
  rw [Real.log_pow] at l
  norm_num at l
  linarith

-- The infinite-volume correlation inequality and the lattice integral
-- estimate are external premises, made explicit in this certificate.
theorem distant_agreement (I c : ℝ) (watson : I ≤ 0.5055)
    (infrared : 1 - I / (2 * Real.log (3/2)) ≤ c) :
    0.688 < (1+c)/2 := by
  have l := log_bounds.1
  have h : I / (2 * Real.log (3/2)) < 0.624 := by
    apply (div_lt_iff₀ (by linarith : 0 < 2 * Real.log (3/2))).mpr
    linarith
  linarith

-- A product of link agreements on a simple path compares its endpoints
-- after transporting the frame. This identity also works for arbitrary
-- sets of distinct edges. Weight both signs of each frame by history count.
theorem transport (s : V → Bool) (P : Finset E) :
    (∑ t : E → Bool, (weight a b t m s : ℤ) *
      ∏ e, (if e ∈ P then (if agrees a b t s e then 1 else -1 : ℤ) else 1)) =
    2 ^ Fintype.card V * ∏ e,
      (if e ∈ P then (6:ℤ)^m - 4^m else 6^m + 4^m) := by
  let g (e : E) (c : Bool) : ℤ :=
    (if s (a e) = xor (s (b e)) c then 6 else 4) ^ m *
    (if e ∈ P then (if s (a e) = xor (s (b e)) c then 1 else -1) else 1)
  have eq (e : E) : ∑ c, g e c =
      if e ∈ P then (6:ℤ)^m - 4^m else 6^m + 4^m := by
    rw [Fintype.sum_bool]
    simp only [g]
    cases s (a e) <;> cases s (b e) <;> by_cases h : e ∈ P <;> simp [h] <;> ring
  have w (t : E → Bool) : (weight a b t m s : ℤ) *
      (∏ e, (if e ∈ P then (if agrees a b t s e then 1 else -1 : ℤ) else 1)) =
      2 ^ Fintype.card V * ∏ e, g e (t e) := by
    rw [count]
    push_cast
    simp only [g,agrees,Finset.prod_mul_distrib,mul_assoc]
  simp only [w,← Finset.mul_sum]
  rw [← Fintype.prod_sum g]
  simp only [eq]

end DeepThought.SharedArrow
