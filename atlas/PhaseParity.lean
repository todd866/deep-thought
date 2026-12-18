import ReversibleRead

namespace DeepThought.PhaseParity

/-- A conjugate pair of leading spectral masses and the remaining energy. -/
theorem cubicCap (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ca : a ≤ 16/25) (cb : b ≤ 16/25) (energy : a^2 + b^2 = 1/2) :
    2 * (a^3 + b^3) ≤ 29/50 := by
  have low : 17/50 ≤ a+b := by
    nlinarith [mul_nonneg ha hb]
  have mid : 47/50 ≤ a+b := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr ca) (sub_nonneg.mpr cb),
      mul_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr h.le)]
  have id : 2*(a^3 + b^3) = (a+b)*(3/2-(a+b)^2) := by
    nlinarith [congrArg (fun x : ℝ => (a+b)*x) energy]
  rw [id]
  have sq : 3/2 ≤ (a+b)^2 + 47/50*(a+b) + (47/50)^2 := by
    nlinarith [sq_nonneg (a+b)]
  nlinarith [mul_nonneg (sub_nonneg.mpr mid) (sub_nonneg.mpr sq)]

/-- In a finite spectral tail every magnitude is bounded by its l2 radius. -/
theorem cubicTail {ι : Type} (s : Finset ι) (f : ι → ℝ) (b : ℝ)
    (cap : ∀ i ∈ s, f i ≤ b) (energy : ∑ i ∈ s, (f i)^2 ≤ b^2)
    (hb : 0 ≤ b) : ∑ i ∈ s, (f i)^3 ≤ b^3 := by
  calc
    _ ≤ ∑ i ∈ s, b * (f i)^2 := by
      apply Finset.sum_le_sum
      intro i hi
      rw [pow_succ' (f i) 2]
      exact mul_le_mul_of_nonneg_right (cap i hi) (sq_nonneg _)
    _ = b * ∑ i ∈ s, (f i)^2 := by rw [Finset.mul_sum]
    _ ≤ b * b^2 := mul_le_mul_of_nonneg_left energy hb
    _ = _ := by ring

theorem noiseFloor (c : ℝ) (hc : |c| ≤ 29/50) :
    21/100 ≤ (1-|c|)/2 := by linarith

/-- Pair a point with its reflection in the nearest sign boundary. -/
theorem pairedCap (p q B L d : ℝ) (hp : |p-1| ≤ B) (hq : |q-1| ≤ B)
    (lip : |p-q| ≤ L*(2*d)) : |(p-q)/2| ≤ min B (L*d) := by
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  apply le_min
  · rcases abs_le.mp hp with ⟨a,b⟩
    rcases abs_le.mp hq with ⟨c,e⟩
    have h : |p-q| ≤ 2*B := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  · linarith

theorem pairedAttainment (B L d : ℝ) :
    ((1 + min B (L*d)) - (1 - min B (L*d)))/2 = min B (L*d) := by ring

/-- Signed distance across opposite cells obeys the same Lipschitz bound. -/
theorem oppositeCells (B L d e dist : ℝ) (h : d+e ≤ dist) (hl : 0 ≤ L) :
    min B (L*d) + min B (L*e) ≤ L*dist := by
  linarith [min_le_right B (L*d), min_le_right B (L*e),
    mul_le_mul_of_nonneg_left h hl]

/-- Track the probability of zero or one failure when adding a factor. -/
theorem productStep (p s x : ℝ) (hp : 0 ≤ p) (hs : 0 ≤ s) (h : p+s ≤ 1)
    (hx : 0 ≤ x) (hu : x ≤ 1) :
    0 ≤ p*x ∧ p*x + (s*x + p*(1-x)) ≤ 1 := by
  refine ⟨mul_nonneg hp hx, ?_⟩
  linarith [mul_nonneg hs (sub_nonneg.mpr hu)]

/-- Each arc of a long chord supplies k early removals. -/
theorem shortChords (length : ℕ → ℕ) (k : ℕ) (left right short : Finset ℕ)
    (sep : Disjoint left right) (nl : left.card = k) (nr : right.card = k)
    (early : ∀ i ∈ left ∪ right, length i ≤ 2*k-1)
    (cover : ∀ i ∈ left ∪ right, length i ≤ 2*k-1 → i ∈ short) :
    2*k ≤ short.card := by
  have h : left ∪ right ⊆ short := fun i hi => cover i hi (early i hi)
  have bound := Finset.card_le_card h
  rw [Finset.card_union_of_disjoint sep, nl, nr] at bound
  omega

/-- The zero-based j-th ordered chord spans at most j+1 cell steps. -/
theorem chordQuantile (steps j : ℕ) (odd : ∃ t, steps = 2*t+1)
    (count : ∀ k : ℕ, 2*k+1 ≤ steps → 2*k ≤ j) :
    steps ≤ j+1 := by
  obtain ⟨t, rfl⟩ := odd
  have h := count t le_rfl
  omega

/-- Overshoot within a quantile bin is at most its width. -/
theorem meshBound (u width : ℝ) (j steps : ℕ) (hw : 0 ≤ width)
    (lo : j*width ≤ u) (rank : steps ≤ j+1) :
    steps*width ≤ u+width := by
  have h : (steps : ℝ) ≤ (j : ℝ)+1 := by exact_mod_cast rank
  linarith [mul_le_mul_of_nonneg_right h hw]

/-- In a complete adaptive path mask all lower moments cancel. -/
theorem pathBias {ι Ω : Type} (coords : Finset ι) (worlds : Finset Ω)
    (f : Ω → ℝ) (sign : Ω → ι → ℝ)
    (zero : ∀ t ∈ coords.powerset, t ≠ coords →
      ∑ x ∈ worlds, f x * ∏ i ∈ t, sign x i = 0) :
    (∑ x ∈ worlds, f x * ∏ i ∈ coords, (sign x i + 1)) =
      ∑ x ∈ worlds, f x * ∏ i ∈ coords, sign x i := by
  classical
  simp only [Finset.prod_add_one, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_single coords zero (by simp)

/-- Absolute conditional biases cannot increase on averaging over leaves. -/
theorem pathAverage {ι : Type} (s : Finset ι) (mass bias : ι → ℝ) (cap : ℝ)
    (pos : ∀ i ∈ s, 0 ≤ mass i) (total : ∑ i ∈ s, mass i = 1)
    (h : ∀ i ∈ s, |bias i| ≤ cap) :
    (∑ i ∈ s, mass i * |bias i|) ≤ cap := by
  calc
    _ ≤ ∑ i ∈ s, mass i * cap := Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (h i hi) (pos i hi)
    _ = cap := by rw [← Finset.sum_mul, total, one_mul]

/-- Triple-angle form of the smooth collective reader. -/
theorem harmonicGate (x : ℝ) :
    (9*Real.cos x - Real.cos (3*x))/8 =
      (3*Real.cos x - (Real.cos x)^3)/2 := by
  rw [Real.cos_three_mul]
  ring

/-- On cheap leaves the unused joint contrast pays for the probability
of an early stop. The other leaves retain nonnegative slack. -/
theorem unusedContrast {ι : Type} (s : Finset ι) (joint gain cheap : ι → ℝ)
    (A err : ℝ) (total : ∑ i ∈ s, joint i = A)
    (gap : ∀ i ∈ s, (A-err)*cheap i ≤ joint i - gain i) :
    (A-err)*(∑ i ∈ s, cheap i) ≤ A - ∑ i ∈ s, gain i := by
  have h := Finset.sum_le_sum gap
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, total] at h
  exact h

/-- Either transcript depth or self-information can be used as cost. -/
theorem meanReadCost (A err gain cheap cost cutoff : ℝ)
    (gap : (A-err)*cheap ≤ A-gain) (payment : cutoff*(1-cheap) ≤ cost)
    (he : err ≤ A) (hc : 0 ≤ cutoff) :
    cutoff*(gain-err) ≤ cost*(A-err) := by
  linarith [mul_le_mul_of_nonneg_left gap hc,
    mul_le_mul_of_nonneg_right payment (sub_nonneg.mpr he)]

theorem activate (target contrast : ℝ) (h : 0 < contrast) :
    target / contrast * contrast = target := by
  exact div_mul_cancel₀ target h.ne'

/-- Bound one row of the absolute-value transfer matrix. -/
theorem readRow {ι : Type} (s : Finset ι) (mass gain : ι → ℝ) (r b : ℝ)
    (pos : ∀ i ∈ s, 0 ≤ mass i) (hb : 0 ≤ b)
    (cap : ∑ i ∈ s, mass i ≤ r) (bound : ∀ i ∈ s, gain i ≤ b) :
    ∑ i ∈ s, mass i * gain i ≤ r*b := by
  calc
    _ ≤ ∑ i ∈ s, mass i * b := Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (bound i hi) (pos i hi)
    _ = (∑ i ∈ s, mass i)*b := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right cap hb

theorem readDecay (gain : ℕ → ℝ) (r b : ℝ) (hr : 0 ≤ r)
    (last : gain 0 ≤ b) (step : ∀ i, gain (i+1) ≤ r * gain i) (k : ℕ) :
    gain k ≤ r^k * b := by
  induction k with
  | zero => simpa using last
  | succ k ih =>
    apply (step k).trans
    rw [pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left ih hr

/-- Applies in particular to a finite cyclic accumulator. -/
theorem recoverSum {G : Type} [AddGroup G] (old digit : G) :
    old + digit - digit = old := add_sub_cancel_right old digit

/-- Upper branch of the path contrast envelope, with the exponential
and tangent inequalities supplied separately. -/
theorem pathUpper (R h x q : ℝ) (hq : 0 ≤ q)
    (hh : 0 ≤ h) (expBound : q*(1+x) ≤ 1)
    (tangent : R-h ≤ h*x) : R*q ≤ h := by
  calc
    _ ≤ (h*(1+x))*q := by
      apply mul_le_mul_of_nonneg_right _ hq
      linarith
    _ = h*(q*(1+x)) := by ring
    _ ≤ h := by simpa using mul_le_mul_of_nonneg_left expBound hh

/-- Extend the line to the convex lower branch. -/
theorem pathLower (R h h₀ q q₀ q₁ t : ℝ) (hr : 0 ≤ R)
    (ht : 0 ≤ t) (base : 0 ≤ q₀) (mix : h = t*h₀)
    (chord : q ≤ (1-t)*q₀ + t*q₁) (top : R*q₁ ≤ h₀) :
    R*q ≤ R*q₀ + h := by
  rw [mix]
  linarith [mul_le_mul_of_nonneg_left chord hr, mul_le_mul_of_nonneg_left top ht,
    mul_nonneg (mul_nonneg hr ht) base]

/-- Bound the information spent on paths below the survival cutoff. -/
theorem idleBudget (active idle R goal err q slack : ℝ)
    (cap : active + idle ≤ R*goal + slack)
    (line : R*(q-err) ≤ active) (enough : goal ≤ q) (hr : 0 ≤ R) :
    idle ≤ slack + R*err := by
  linarith [mul_le_mul_of_nonneg_left enough hr]

/-- Disjoint first failures turn a terminal prediction error into a bound
uniform over the full interval, without a factor for its length. -/
theorem persistentFlag {ι : Type} (s : Finset ι)
    (first wrong : ι → ℝ) (terminal start : ℝ)
    (localRisk : ∀ i ∈ s, first i ≤ 2 * wrong i)
    (disjoint : ∑ i ∈ s, wrong i ≤ terminal) :
    start + ∑ i ∈ s, first i ≤ start + 2 * terminal := by
  have h := Finset.sum_le_sum localRisk
  rw [← Finset.mul_sum] at h
  linarith

/-- An additive state entropy bound from path entropy and shared bits. -/
theorem stateCost (path mean floor flag loss : ℝ)
    (lower : floor ≤ path) (shared : flag - loss ≤ mean - path) :
    floor + flag - loss ≤ mean := by linarith

/-- A near-extremal first harmonic locates a point in the unit disk. -/
theorem diskDefect (x y u v : ℝ) (disk : x^2+y^2 ≤ 1) (unit : u^2+v^2 = 1) :
    (x-u)^2 + (y-v)^2 ≤ 2*(1-(x*u+y*v)) := by
  linarith

/-- Conditional squared-increment identity in coordinates rotating with
the observed phase. -/
theorem rotationVariance {ι : Type} (s : Finset ι) (p x y : ι → ℝ)
    (a b : ℝ) (total : ∑ i ∈ s, p i = 1)
    (mx : ∑ i ∈ s, p i*x i = a) (my : ∑ i ∈ s, p i*y i = b) :
    ∑ i ∈ s, p i*((x i-a)^2+(y i-b)^2) =
      (∑ i ∈ s, p i*((x i-1)^2+(y i)^2)) - ((a-1)^2+b^2) := by
  calc
    _ = ∑ i ∈ s, (p i*((x i-1)^2+(y i)^2) + (2-2*a)*(p i*x i) -
        (2*b)*(p i*y i) + (a^2+b^2-1)*p i) := by
      apply Finset.sum_congr rfl
      intros
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, mx, my, total]
      ring

/-- A first crossing costs at least half the squared error in terminal defect. -/
theorem firstPhaseError {ι : Type} (s : Finset ι) (mass defect : ι → ℝ)
    (r budget : ℝ) (hit : ∀ i ∈ s, r^2 * mass i ≤ 2 * defect i)
    (disjoint : ∑ i ∈ s, defect i ≤ budget) :
    r^2 * (∑ i ∈ s, mass i) ≤ 2 * budget := by
  have h := Finset.sum_le_sum hit
  rw [← Finset.mul_sum, ← Finset.mul_sum] at h
  linarith

/-- A sample near the midpoint lies strictly inside a long edge.
Both new arcs are short enough for a full clique. -/
theorem midpointSplit (r e d len x : ℝ)
    (room : 3*e + 2*d < r) (long : r-e < len) (edge : len ≤ r+e)
    (near : |x - len/2| ≤ d) :
    0 < x ∧ x < len ∧ x+e < r ∧ len-x+e < r := by
  obtain ⟨lo, hi⟩ := abs_le.mp near
  constructor
  · linarith
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Three short signed increments closing modulo circumference two
cannot wind around the circle. -/
theorem noTriangleWinding (r e x y z : ℝ) (k : ℤ)
    (small : r+e < 2/3) (hx : |x| ≤ r+e) (hy : |y| ≤ r+e)
    (hz : |z| ≤ r+e) (closed : x+y+z = 2*k) : k = 0 := by
  obtain ⟨lx, ux⟩ := abs_le.mp hx
  obtain ⟨ly, uy⟩ := abs_le.mp hy
  obtain ⟨lz, uz⟩ := abs_le.mp hz
  have h1 : (-1 : ℝ) < (k : ℝ) := by linarith
  have h2 : (k : ℝ) < 1 := by linarith
  have hk : (-1 : ℤ) < k := by exact_mod_cast h1
  have hl : k < 1 := by exact_mod_cast h2
  omega

/-- Lifted simplex vertices stay within one span of their weighted mean. -/
theorem liftMean {ι : Type} (s : Finset ι) (w x : ι → ℝ) (v width : ℝ)
    (pos : ∀ i ∈ s, 0 ≤ w i) (total : ∑ i ∈ s, w i = 1)
    (near : ∀ i ∈ s, |x i - v| ≤ width) :
    |(∑ i ∈ s, w i * x i) - v| ≤ width := by
  have lo : ∀ i ∈ s, w i * (v-width) ≤ w i * x i := by
    intro i hi
    apply mul_le_mul_of_nonneg_left _ (pos i hi)
    linarith [(abs_le.mp (near i hi)).1]
  have hi : ∀ i ∈ s, w i * x i ≤ w i * (v+width) := by
    intro i h
    apply mul_le_mul_of_nonneg_left _ (pos i h)
    linarith [(abs_le.mp (near i h)).2]
  have l := Finset.sum_le_sum lo
  have u := Finset.sum_le_sum hi
  rw [← Finset.sum_mul, total, one_mul] at l u
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Image of induced maps, given the two homotopy identities. -/
theorem persistentImage {X Y T : Type} (project : X → T) (sectionMap : T → X)
    (includeMap : X → Y) (recover : Y → T)
    (left : ∀ t, recover (includeMap (sectionMap t)) = t)
    (factor : ∀ x, includeMap x = includeMap (sectionMap (project x))) :
    Function.Injective (fun t => includeMap (sectionMap t)) ∧
      Set.range includeMap = Set.range (fun t => includeMap (sectionMap t)) := by
  constructor
  · intro a b h
    have eq : recover (includeMap (sectionMap a)) = recover (includeMap (sectionMap b)) :=
      congrArg recover h
    rwa [left, left] at eq
  · ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨project x, (factor x).symm⟩
    · rintro ⟨t, rfl⟩
      exact ⟨sectionMap t, rfl⟩

/-- A shared path budget gives a per-channel bound if every other
channel pays its own floor. -/
theorem channelBudget {ι : Type} [DecidableEq ι] (s : Finset ι) (j : ι)
    (hj : j ∈ s) (cost baseline : ι → ℝ) (slack : ℝ)
    (floor : ∀ i ∈ s, baseline i ≤ cost i)
    (budget : (∑ i ∈ s, cost i) ≤ (∑ i ∈ s, baseline i) + slack) :
    cost j ≤ baseline j + slack := by
  have other := Finset.sum_le_sum (s := s.erase j)
    (fun i hi => floor i (Finset.mem_of_mem_erase hi))
  rw [← Finset.add_sum_erase s cost hj, ← Finset.add_sum_erase s baseline hj] at budget
  linarith

/-- Finite weighted union bound for failures of simultaneous activity. -/
theorem jointCoverage {ι Ω : Type} (channels : Finset ι) (paths : Finset Ω)
    (p active : Ω → ℝ) (miss : ι → Ω → ℝ)
    (mass : ∑ x ∈ paths, p x = 1)
    (cover : ∀ x ∈ paths, p x - active x ≤ ∑ j ∈ channels, miss j x) :
    1 - (∑ j ∈ channels, ∑ x ∈ paths, miss j x) ≤ ∑ x ∈ paths, active x := by
  have h := Finset.sum_le_sum cover
  rw [Finset.sum_sub_distrib, mass, Finset.sum_comm] at h
  linarith

/-- For equally biased flags each off-diagonal entry is x.
A sufficiently small conditional entropy budget forces agreement. -/
theorem flagAgreement (p x slack : ℝ) (h₀ : 0 ≤ 1-p-x) (h₁ : 0 ≤ p-x)
    (risk : 2*(min (1-p-x) x + min x (p-x)) ≤ slack)
    (low : slack < 2*p) (high : slack < 2*(1-p))
    (asym : slack < 2*|1-2*p|) : 4*x ≤ slack := by
  rcases le_total (1-p-x) x with a | a <;>
    rcases le_total x (p-x) with b | b
  · rw [min_eq_left a, min_eq_left b] at risk
    linarith
  · rw [min_eq_left a, min_eq_right b] at risk
    rcases le_total 0 (1-2*p) with h | h
    · rw [abs_of_nonneg h] at asym
      linarith
    · rw [abs_of_nonpos h] at asym
      linarith
  · rw [min_eq_right a, min_eq_left b] at risk
    linarith
  · rw [min_eq_right a, min_eq_right b] at risk
    linarith

/-- Subtract both decoding errors from the shared mask entropy. -/
theorem sharedMask (common mask leftError rightError joint : ℝ)
    (first : mask - leftError ≤ joint)
    (second : joint ≤ common + rightError) :
    mask - (leftError + rightError) ≤ common := by linarith

/-- A bound on the k-th largest radius from an aggregate contrast target. -/
theorem radiusFloor (total top rest mean : ℝ) (positive : 0 < rest)
    (budget : total ≤ top + rest * mean) :
    (total-top)/rest ≤ mean := by
  apply (div_le_iff₀ positive).mpr
  linarith

/-- Union bound and second moment on paths missing every code point. -/
theorem quantisationLoss (hit width cell u cost : ℝ)
    (cover : hit ≤ width*cell) (small : width*cell ≤ 1/2)
    (outside : (1-hit)*u^2 ≤ cost) : u^2/2 ≤ cost := by
  have h : 0 ≤ 1/2-hit := by linarith
  linarith [mul_nonneg h (sq_nonneg u)]

/-- Total rotating-frame variance pays for each conditional quantisation. -/
theorem roundBudget (n : ℕ) (v : ℕ → ℝ) (charge cap : ℝ)
    (initial : 0 ≤ v 0) (last : v n ≤ cap)
    (step : ∀ i < n, v i + charge ≤ v (i+1)) :
    n * charge ≤ cap := by
  have h : ∀ k ≤ n, (k : ℝ)*charge ≤ v k := by
    intro k
    induction k with
    | zero => intro _; simpa using initial
    | succ k ih =>
      intro hk
      rw [Nat.cast_succ]
      linarith [ih (by omega), step k (by omega)]
  exact (h n le_rfl).trans last

/-- A candidate close to the upper score retains a further coordinate
unless the tolerance already covers half the surplus. -/
theorem surplusRadius (k d h t score r : ℝ) (near : k+h-t ≤ score)
    (ordered : score ≤ k+d*r) : h ≤ 2*t ∨ h ≤ 2*d*r := by
  by_cases a : h ≤ 2*t
  · exact Or.inl a
  · right
    linarith

/-- Difference-of-powers form of the integer-boundary potential step. -/
theorem surplusStep (j : ℕ) (x y c : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : 0 < y) (drift : c*y ≤ y^(j+2) - x^(j+2)) :
    c ≤ 2*(y^(j+1) - x^(j+1)) := by
  have p : y*x^(j+1) ≤ x*y^(j+1) := by
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy j)
      (mul_nonneg hx hy.le)
    rw [pow_succ, pow_succ]
    linarith
  have q := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy (j+1))
    (sub_nonneg.mpr hxy)
  apply le_of_mul_le_mul_right _ hy
  rw [pow_succ y (j+1), pow_succ x (j+1)] at drift
  linarith

end DeepThought.PhaseParity
