import PhaseEcho

namespace DeepThought.ReversibleRead
open Finset
variable {α : Type} [DecidableEq α]

/-- Two injective transitions with strictly nested accepting preimages
cannot cover exactly the same set of states. -/
theorem reachableGrowth (S T : Finset α) (z o : α → α)
    (iz : Set.InjOn z ↑S) (io : Set.InjOn o ↑S)
    (hz : S.image z ⊆ T) (ho : S.image o ⊆ T)
    (f : α → ℕ) (mono : ∀ x ∈ S, f (o x) ≤ f (z x))
    (strict : ∃ x ∈ S, f (o x) < f (z x)) : S.card < T.card := by
  have gap : ∑ x ∈ S.image o, f x < ∑ x ∈ S.image z, f x := by
    rw [sum_image io, sum_image iz]
    exact sum_lt_sum mono strict
  by_contra! h
  have a : S.image z = T := eq_of_subset_of_card_le hz
    (by rw [card_image_iff.mpr iz]; exact h)
  have b : S.image o = T := eq_of_subset_of_card_le ho
    (by rw [card_image_iff.mpr io]; exact h)
  rw [a,b] at gap
  exact lt_irrefl _ gap

theorem strictGrowth (S T : Finset α) (z o : α → α)
    (iz : Function.Injective z) (io : Function.Injective o)
    (hz : S.image z ⊆ T) (ho : S.image o ⊆ T)
    (f : α → ℕ) (mono : ∀ x ∈ S, f (o x) ≤ f (z x))
    (strict : ∃ x ∈ S, f (o x) < f (z x)) : S.card < T.card :=
  reachableGrowth S T z o iz.injOn io.injOn hz ho f mono strict

/-- A state may be reached at several different Hamming weights. -/
structure Machine (α : Type) [DecidableEq α] where
  states : ℕ → Finset α
  reach : ℕ → α → ℕ → Prop
  zero : ℕ → α → α
  one : ℕ → α → α
  iz : ∀ i, Function.Injective (zero i)
  io : ∀ i, Function.Injective (one i)
  valid : ∀ i x, x ∈ states i ↔ ∃ k, k ≤ i ∧ reach i x k
  initial : ∃ x, reach 0 x 0
  zstep : ∀ i x k, reach i x k → reach (i+1) (zero i x) k
  ostep : ∀ i x k, reach i x k → reach (i+1) (one i x) (k+1)

variable (M : Machine α)

theorem eachWeight (n k : ℕ) (le : k ≤ n) : ∃ x, M.reach n x k := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    rw [this]
    exact M.initial
  | succ n ih =>
    cases k with
    | zero =>
      obtain ⟨x,r⟩ := ih 0 (by omega)
      exact ⟨_,M.zstep n x 0 r⟩
    | succ k =>
      obtain ⟨x,r⟩ := ih k (by omega)
      exact ⟨_,M.ostep n x k r⟩

theorem thresholdWidth (n e : ℕ) (small : e < n) (f : α → ℕ)
    (ok : ∀ x k, M.reach n x k → f x = if k ≤ e then 1 else 0) :
    n+1 ≤ (M.states n).card := by
  induction n generalizing e f with
  | zero => omega
  | succ n ih =>
    have grow : (M.states n).card < (M.states (n+1)).card := by
      apply strictGrowth _ _ _ _ (M.iz n) (M.io n) _ _ f
      all_goals
        first
        | intro x hx
          obtain ⟨k,h,r⟩ := (M.valid n x).mp hx
          rw [ok _ _ (M.ostep n x k r), ok _ _ (M.zstep n x k r)]
          split_ifs <;> omega
        | obtain ⟨x,r⟩ := eachWeight M n e (by omega)
          refine ⟨x,(M.valid n x).mpr ⟨e,by omega,r⟩,?_⟩
          rw [ok _ _ (M.ostep n x e r), ok _ _ (M.zstep n x e r)]
          simp
        | intro y hy
          obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
          obtain ⟨k,h,r⟩ := (M.valid n x).mp hx
          apply (M.valid (n+1) _).mpr
          first
          | exact ⟨k,by omega,M.zstep n x k r⟩
          | exact ⟨k+1,by omega,M.ostep n x k r⟩
    have prev : n+1 ≤ (M.states n).card := by
      by_cases low : e < n
      · exact ih e low (fun x => f (M.zero n x)) (fun x k r => ok _ _ (M.zstep n x k r))
      by_cases base : n = 0
      · subst n
        obtain ⟨x,r⟩ := M.initial
        exact card_pos.mpr ⟨x,(M.valid 0 x).mpr ⟨0,le_rfl,r⟩⟩
      apply ih (e-1) (by omega) (fun x => f (M.one n x))
      intro x k r
      rw [ok _ _ (M.ostep n x k r)]
      split_ifs <;> omega
    omega

/-- Compare schedules by number of merge layers, breaking ties by width.
An injective layer costs one extra state. A merge can reach the floor b. -/
theorem greedyStep (W b g x u v G X U V : ℕ)
    (prev : g < x ∨ (g = x ∧ u ≤ v))
    (greedy : (u < W ∧ G = g ∧ U = u+1) ∨ (u = W ∧ G = g+1 ∧ U = b))
    (other : (X = x ∧ v < V) ∨ X = x+1)
    (floorBound : b ≤ V) (cap : V ≤ W) :
    G < X ∨ (G = X ∧ U ≤ V) := by
  omega

theorem greedyOptimal (W : ℕ) (b g x u v : ℕ → ℕ) (n : ℕ)
    (start : g 0 = x 0 ∧ u 0 ≤ v 0)
    (greedy : ∀ i < n, (u i < W ∧ g (i+1) = g i ∧ u (i+1) = u i+1) ∨
      (u i = W ∧ g (i+1) = g i+1 ∧ u (i+1) = b (i+1)))
    (other : ∀ i < n, (x (i+1) = x i ∧ v i < v (i+1)) ∨ x (i+1) = x i+1)
    (bounds : ∀ i < n, b (i+1) ≤ v (i+1) ∧ v (i+1) ≤ W) :
    g n < x n ∨ (g n = x n ∧ u n ≤ v n) := by
  induction n with
  | zero => exact Or.inr start
  | succ n ih =>
    have h := ih (fun i a => greedy i (by omega)) (fun i a => other i (by omega))
      (fun i a => bounds i (by omega))
    exact greedyStep W (b (n+1)) _ _ _ _ _ _ _ _ h (greedy n (by omega))
      (other n (by omega)) (bounds n (by omega)).1 (bounds n (by omega)).2

/-- Weights in the unclamped interval have distinct future behaviours. -/
theorem separatingSuffix {n i e a b : ℕ} (hi : i ≤ n)
    (lo : e-(n-i) ≤ a) (ord : a < b) (high : b ≤ e+1) :
    ∃ k : ℕ, k ≤ n-i ∧ a+k ≤ e ∧ e < b+k := by
  exact ⟨e-a, by omega, by omega, by omega⟩

/-- Smallest count sufficient for all suffix decisions. -/
def clampCount (B e i k : ℕ) := max (e-(B-i)) (min k (e+1))

theorem futureEquiv (B e i x y : ℕ) :
    clampCount B e i x = clampCount B e i y ↔
      ∀ t ≤ B-i, (x+t ≤ e ↔ y+t ≤ e) := by
  unfold clampCount
  constructor
  · intro h t ht
    omega
  · intro h
    have hx := h (min (B-i) (e-x)) (min_le_left _ _)
    have hy := h (min (B-i) (e-y)) (min_le_left _ _)
    omega

theorem clampUpdate (B e i x b : ℕ) (hi : i < B) (hb : b ≤ 1) :
    clampCount B e (i+1) (clampCount B e i x+b) =
    clampCount B e (i+1) (x+b) := by
  unfold clampCount
  omega

/-- H is state entropy, lost is local conditional entropy, seen and prior
are mutual informations with the current bit after and before each step.
The chain-rule identity is a premise. No independence is needed here. -/
theorem resetLedger (B : ℕ) (H lost seen prior : ℕ → ℝ)
    (blank : H 0 = 0)
    (step : ∀ i < B, lost i + H (i+1) = H i + seen i - prior i) :
    (∑ i ∈ range B, lost i) + H B = ∑ i ∈ range B, (seen i - prior i) := by
  induction B with
  | zero => simp [blank]
  | succ n ih =>
    have h := ih (fun i a => step i (by omega))
    rw [sum_range_succ, sum_range_succ]
    linarith [step n (by omega)]

/-- Independent-input comparison, assuming the per-step information bound. -/
theorem resetMinimum (B : ℕ) (H lost seen required : ℕ → ℝ)
    (blank : H 0 = 0)
    (step : ∀ i < B, lost i + H (i+1) = H i + seen i)
    (data : ∀ i < B, required i ≤ seen i) :
    (∑ i ∈ range B, required i) ≤ (∑ i ∈ range B, lost i) + H B := by
  have h := resetLedger B H lost seen (fun _ => 0) blank
    (fun i a => by simpa using step i a)
  simp only [sub_zero] at h
  rw [h]
  exact sum_le_sum fun i a => data i (mem_range.mp a)

/-- Keep the decision and parity until the last symbol. -/
def carry (p y : Bool) : Bool × Bool := (p && y, decide (p ≠ y))

theorem recoverParity (p y : Bool) : decide ((carry p y).2 ≠ y) = p := by
  cases p <;> cases y <;> decide

/-- On noiseless support the output and current input recover the old state. -/
theorem recoverOld (p y z : Bool) (hz : z = decide (p ≠ y)) :
    (p && y, z) = carry p y := by
  subst z
  rfl

/-- Avoiding the early merge requires three distinct reachable states. -/
theorem threeStates (s : Bool → Bool → α) (out : α → Bool)
    (ok : ∀ p y, out (s p y) = (p && y))
    (sep : s false false ≠ s true false) :
    ({s false false, s true false, s true true} : Finset α).card = 3 := by
  have h : ∀ p, s p false ≠ s true true := by
    intro p e
    have q := congrArg out e
    simp [ok] at q
  simp [sep, h]

/-- With parity retained, counting mismatches is injective in the old count. -/
theorem countInjective (q z : Bool) :
    Function.Injective (fun c : ℕ => c + if q = z then 0 else 1) := by
  intro a b h
  exact Nat.add_right_cancel h

/-- A wrong threshold decision costs at most slope times estimation error.
The two chord bounds are hypotheses on the delayed charge. -/
theorem thresholdRegret (e estimate cut g base slope : ℝ) (hs : 0 ≤ slope)
    (left : e ≤ cut → slope * (e - cut) ≤ g - base ∧ g ≤ base)
    (right : cut ≤ e → g - base ≤ slope * (e - cut) ∧ base ≤ g) :
    (if estimate ≤ cut then g else base) - min g base ≤ slope * |e - estimate| := by
  have hn := mul_nonneg hs (abs_nonneg (e - estimate))
  split
  · rename_i h
    rcases le_total e cut with he | he
    · rw [min_eq_left (left he).2, sub_self]
      exact hn
    · rw [min_eq_right (right he).2]
      exact (right he).1.trans (mul_le_mul_of_nonneg_left
        ((sub_le_sub_left h e).trans (le_abs_self _)) hs)
  · rename_i h
    rcases le_total e cut with he | he
    · rw [min_eq_left (left he).2, abs_sub_comm]
      have a := mul_le_mul_of_nonneg_left
        ((sub_le_sub_right (le_of_not_ge h) e).trans (le_abs_self _)) hs
      linarith [(left he).1]
    · rw [min_eq_right (right he).2, sub_self]
      exact hn

/-- Use yesterday's negative decision only on the ambiguous branch. -/
def reuse (t p y : Bool) : Bool × Bool :=
  (p && y, if y then (!p && t) else p)

theorem reuseExact (t p y z : Bool) :
    (!(reuse t p y).1, z) = (!(p && y), z) := by
  rfl

theorem reuseCollision (p y : Bool) :
    reuse false p y = reuse true p y ↔ (p = true ∨ y = false) := by
  cases p <;> cases y <;> decide

/-- Two distinct predecessor decisions can be recovered only on branch 01. -/
theorem reuseRead (t : Bool) : (reuse t false true).2 = t := by
  cases t <;> rfl

/-- A common affine minorant on both edges extends to every chord. -/
theorem posteriorChord (F : ℝ → ℝ → ℝ) (a b c y q t : ℝ)
    (ht : 0 ≤ t) (hu : t ≤ 1) (mix : q = (1-t)*y + t)
    (conc : (1-t)*F y y + t*F y 1 ≤ F y q)
    (diag : a + b*y + c*y ≤ F y y)
    (vert : a + b*y + c ≤ F y 1) :
    a + b*y + c*q ≤ F y q := by
  apply le_trans _ conc
  rw [mix]
  nlinarith [mul_le_mul_of_nonneg_left diag (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left vert ht]

/-- Variance identity used for curvature on the diagonal edge. -/
theorem noisyVariance (e y : ℝ) :
    (e + (1-2*e)*y) * (1-(e + (1-2*e)*y)) =
      e*(1-e) + (1-2*e)^2*y*(1-y) := by
  ring

omit [DecidableEq α] in
/-- Arbitrarily many posterior states reduce to the two fixed means. -/
theorem posteriorAverage (s : Finset α) (w y q : α → ℝ)
    (F : ℝ → ℝ → ℝ) (a b c : ℝ) (pos : ∀ i ∈ s, 0 ≤ w i)
    (mass : ∑ i ∈ s, w i = 1)
    (my : ∑ i ∈ s, w i * y i = 1/3)
    (mq : ∑ i ∈ s, w i * q i = 2/3)
    (bound : ∀ i ∈ s, a + b*y i + c*q i ≤ F (y i) (q i)) :
    a + b/3 + 2*c/3 ≤ ∑ i ∈ s, w i * F (y i) (q i) := by
  calc
    _ = ∑ i ∈ s, (a*w i + b*(w i*y i) + c*(w i*q i)) := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
        mass, my, mq]
      ring
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      convert mul_le_mul_of_nonneg_left (bound i hi) (pos i hi) using 1
      ring

/-- Cancellation of the shared Z term in a batch step, given the two
chain-rule expansions and the information bound for the count. -/
theorem countLeak (extraY extraZ carryZ joint residual budget : ℝ)
    (chain : extraY + carryZ - extraZ = joint - residual)
    (nonneg : 0 ≤ residual) (cap : joint ≤ budget) :
    extraY - extraZ + carryZ ≤ budget := by
  linarith

/-- The whole batch pays only the entropy of its terminal count plus
the accumulated error in the three mutual informations per step. -/
theorem batchBound (n : ℕ) (cost potential : ℕ → ℝ) (floor err : ℝ)
    (blank : potential 0 = 0)
    (step : ∀ i < n, cost i - floor ≤
      potential (i+1) - potential i + 3*err) :
    (∑ i ∈ range n, cost i) ≤ n*(floor + 3*err) + potential n := by
  induction n with
  | zero => simp [blank]
  | succ n ih =>
    rw [sum_range_succ, Nat.cast_succ]
    have h := ih (fun i hi => step i (by omega))
    linarith [step n (by omega)]

/-- The two conditional count entropies pay for learning and queue usage. -/
theorem adaptiveBatch (n : ℕ) (cost requests samples : ℕ → ℝ) (target err : ℝ)
    (blank : requests 0 + samples 0 = 0)
    (step : ∀ i < n, cost i - target ≤
      (requests (i+1) - requests i) + (samples (i+1) - samples i) + 3*err) :
    (∑ i ∈ range n, cost i) ≤
      n*(target + 3*err) + (requests n + samples n) := by
  apply batchBound n cost (fun i => requests i + samples i) target err blank
  intro i hi
  linarith [step i hi]

/-- Transfer approximate minimisation at an estimated parameter to the true one. -/
theorem plugInLoss (actual chosen best estimatedBest variation grid : ℝ)
    (a : actual ≤ chosen + variation) (b : chosen ≤ estimatedBest + grid)
    (c : estimatedBest ≤ best + variation) :
    actual ≤ best + 2*variation + grid := by
  linarith

end DeepThought.ReversibleRead
