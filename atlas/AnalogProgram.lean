import MajorityProgram
namespace DeepThought.AnalogProgram
open MajorityProgram
noncomputable section

def f (x : ℝ) := x + (3*x-x^3)/24
def clip (x : ℝ) := max (-3) (min 3 x)
def cell (x u : ℝ) := clip (f x + u)
def drive (b : Bool) : ℝ := if b then 10/3 else -10/3
def safe (b : Bool) (x : ℝ) := if b then 1 ≤ x ∧ x ≤ 3 else -3 ≤ x ∧ x ≤ -1
def bit (x : ℝ) : Bool := decide (0 < x)

theorem oddCell (x u : ℝ) : cell (-x) (-u) = -cell x u := by
  have h : f (-x) = -f x := by unfold f; ring
  unfold cell clip
  rw [h]
  simp only [max_def,min_def]
  split_ifs <;> linarith

theorem positive (x u : ℝ) (h : 1 ≤ f x + u) : safe true (cell x u) := by
  simp only [safe,ite_true,cell,clip]
  exact ⟨le_max_of_le_right (le_min (by norm_num) h), max_le (by norm_num) (min_le_left _ _)⟩

theorem writeHigh (x e : ℝ) (hx : -3 ≤ x ∧ x ≤ 3) (he : -1/12 ≤ e) :
    safe true (cell x (10/3+e)) := by
  apply positive
  unfold f
  linarith [mul_nonneg (sq_nonneg (x+3)) (show 0 ≤ 6-x by linarith)]

theorem holdHigh (x e : ℝ) (hx : safe true x) (he : -1/12 ≤ e) :
    safe true (cell x e) := by
  change 1 ≤ x ∧ x ≤ 3 at hx
  apply positive
  unfold f
  have u : 0 ≤ 26-x-x^2 := by nlinarith [hx.1,hx.2]
  linarith [mul_nonneg (sub_nonneg.mpr hx.1) u]

theorem invert (x : ℝ) : safe true (-x) ↔ safe false x := by
  simp [safe]
  constructor <;> intro h <;> constructor <;> linarith

theorem write (b : Bool) (x e : ℝ) (hx : -3 ≤ x ∧ x ≤ 3) (he : |e| ≤ 1/12) :
    safe b (cell x (drive b + e)) := by
  have h := abs_le.mp he
  cases b
  · rw [← invert,← oddCell]
    rw [show -(drive false + e) = 10/3 + -e by simp [drive]; ring]
    exact writeHigh _ _ ⟨by linarith, by linarith⟩ (by linarith)
  · exact writeHigh x e hx (by linarith)

theorem keep (b : Bool) (x e : ℝ) (hx : safe b x) (he : |e| ≤ 1/12) :
    safe b (cell x e) := by
  have h := abs_le.mp he
  cases b
  · rw [← invert,← oddCell]
    exact holdHigh _ _ ((invert x).mpr hx) (by linarith)
  · exact holdHigh x e hx (by linarith)

abbrev State := Input → ℝ
def run (s : State) (p : Bank) (e : ℕ → State) : ℕ → State
  | 0 => fun i => cell (s i) (drive (p i) + e 0 i)
  | n+1 => fun i => cell (run s p e n i) (e (n+1) i)

theorem stable (s : State) (p : Bank) (e : ℕ → State)
    (hs : ∀ i, -3 ≤ s i ∧ s i ≤ 3) (he : ∀ n i, |e n i| ≤ 1/12)
    (n : ℕ) (i : Input) : safe (p i) (run s p e n i) := by
  induction n with
  | zero => exact write _ _ _ (hs i) (he 0 i)
  | succ n ih => exact keep _ _ _ ih (he _ i)

theorem decode (s : State) (p : Bank) (e : ℕ → State)
    (hs : ∀ i, -3 ≤ s i ∧ s i ≤ 3) (he : ∀ n i, |e n i| ≤ 1/12)
    (n : ℕ) : read (bit ∘ run s p e n) = p := by
  funext i
  rw [lookup, Function.comp_apply]
  have h := stable s p e hs he n i
  cases b : p i <;> rw [b] at h <;> simp [safe] at h <;> simp [bit] <;> linarith

/-- A continuing adverse bias above the restoring peak defeats even a saturated cell. -/
theorem failure (x : ℕ → ℝ) (r : ℝ) (hr : 1/12 < r)
    (law : ∀ n, x (n+1) = cell (x n) (-r)) : ∃ n, bit (x n) = false := by
  by_contra! h
  have pos : ∀ n, 0 < x n := by simpa [bit] using h
  have bound : ∀ n : ℕ, x n ≤ x 0 - n * (r - 1/12) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have a := pos (n+1)
      rw [law] at a ⊢
      unfold cell clip at a ⊢
      have w : 0 < min 3 (f (x n) + -r) :=
        (lt_max_iff.mp a).resolve_left (by norm_num)
      rw [max_eq_right (by linarith : -3 ≤ min 3 (f (x n) + -r)), Nat.cast_succ]
      apply le_trans (min_le_right _ _)
      unfold f
      linarith [mul_nonneg (sq_nonneg (x n - 1)) (show 0 ≤ x n + 2 by linarith [pos n])]
  obtain ⟨n,hn⟩ := exists_nat_gt (x 0 / (r - 1/12))
  rw [div_lt_iff₀ (by linarith : 0 < r - 1/12)] at hn
  linarith [pos n,bound n]

def reliable (r : ℝ) := ∀ (s : State) (p : Bank) (e : ℕ → State),
    (∀ i, -3 ≤ s i ∧ s i ≤ 3) → (∀ n i, |e n i| ≤ r) →
    ∀ n, read (bit ∘ run s p e n) = p

theorem threshold (r : ℝ) : reliable r ↔ r ≤ 1/12 := by
  constructor
  · intro ok
    by_contra! hr
    let s : State := fun _ => 0
    let p : Bank := fun _ => true
    let e : ℕ → State := fun _ _ => -r
    let i : Input := (false,false)
    obtain ⟨n,hn⟩ := failure (fun k => run s p e k i) r hr (fun _ => rfl)
    have u := congrFun (ok s p e (by intro j; norm_num [s])
      (by intro k j; simp [e,abs_of_pos (show 0 < r by linarith)]) n) i
    rw [lookup,Function.comp_apply,hn] at u
    contradiction
  · intro hr s p e hs he n
    exact decode s p e hs (fun k j => (he k j).trans hr) n

variable {J : Type} [Fintype J]

def mix (w : J → ℝ) (z : ℕ → Input → J → ℝ) (n : ℕ) (i : Input) :=
  ∑ j, w j * z n i j

def robust (w : J → ℝ) := ∀ (s : State) (p : Bank) (z : ℕ → Input → J → ℝ),
    (∀ i, -3 ≤ s i ∧ s i ≤ 3) → (∀ n i j, |z n i j| ≤ 1) →
    ∀ n, read (bit ∘ run s p (mix w z) n) = p

theorem collective (w : J → ℝ) : robust w ↔ (∑ j, |w j|) ≤ 1/12 := by
  constructor
  · intro ok
    by_contra! hr
    let z : ℕ → Input → J → ℝ := fun _ _ j => if w j < 0 then 1 else -1
    have aligned (n : ℕ) (i : Input) : mix w z n i = -(∑ j, |w j|) := by
      unfold mix
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : w j < 0
      · simp [z,h,abs_of_neg h]
      · simp [z,h,abs_of_nonneg (le_of_not_gt h)]
    let s : State := fun _ => 0
    let p : Bank := fun _ => true
    let i : Input := (false,false)
    obtain ⟨n,hn⟩ := failure (fun k => run s p (mix w z) k i) _ hr
      (fun k => by simp only [run,aligned])
    have u := congrFun (ok s p z (by intro j; norm_num [s])
      (by intro k a j; unfold z; split <;> norm_num) n) i
    rw [lookup,Function.comp_apply,hn] at u
    contradiction
  · intro h s p z hs hz n
    apply decode s p _ hs _ n
    intro k i
    unfold mix
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_trans ?_ h)
    apply Finset.sum_le_sum
    intro j _
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hz k i j)

end
end DeepThought.AnalogProgram
