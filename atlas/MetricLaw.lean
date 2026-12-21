import MetricBalance
namespace DeepThought.MetricLaw
open Finset
noncomputable section

/-- h m counts sites with m other hidden non-neighbours. -/
def rankMass (n : ℕ) (h : ℕ → ℚ) (r : ℕ) :=
  ∑ m ∈ range n, if r ≤ m then h m / ((n:ℚ)*(m+1)) else 0

def denom (n r : ℕ) : ℚ := ((n:ℚ)+2-r)*(n+1-r)
def factor (n s : ℕ) : ℚ := 2*((n:ℚ)+1-s)

/-- s counts all hidden events before the next visible one, minus one. -/
def law (n : ℕ) (h : ℕ → ℚ) (s : ℕ) :=
  factor n s * ∑ r ∈ range (s+1), rankMass n h r / denom n r

def scaled (n : ℕ) (p : ℕ → ℚ) (s : ℕ) := p s / factor n s

def extract (n : ℕ) (p : ℕ → ℚ) : ℕ → ℚ
  | 0 => denom n 0 * scaled n p 0
  | r+1 => denom n (r+1) * (scaled n p (r+1) - scaled n p r)

def decode (n : ℕ) (p : ℕ → ℚ) (m : ℕ) :=
  (n:ℚ)*(m+1)*(extract n p m - extract n p (m+1))

theorem positive (n r : ℕ) (u : r ≤ n) : 0 < factor n r ∧ 0 < denom n r := by
  have h : (r:ℚ) ≤ n := by exact_mod_cast u
  unfold factor denom
  exact ⟨by linarith,mul_pos (by linarith) (by linarith)⟩

theorem cumulative (n : ℕ) (h : ℕ → ℚ) (s : ℕ) (u : s ≤ n) :
    scaled n (law n h) s = ∑ r ∈ range (s+1), rankMass n h r / denom n r := by
  unfold scaled law
  exact mul_div_cancel_left₀ _ (positive n s u).1.ne'

theorem recoverRank (n : ℕ) (h : ℕ → ℚ) (r : ℕ) (u : r ≤ n) :
    extract n (law n h) r = rankMass n h r := by
  have d := (positive n r u).2.ne'
  cases r with
  | zero =>
    rw [extract,cumulative n h 0 u,Finset.sum_range_one]
    field_simp
  | succ r =>
    rw [extract,cumulative n h _ u,cumulative n h r (by omega),Finset.sum_range_succ,
      add_sub_cancel_left]
    field_simp

theorem jump (n : ℕ) (h : ℕ → ℚ) (r : ℕ) (u : r < n) :
    rankMass n h r - rankMass n h (r+1) = h r / ((n:ℚ)*(r+1)) := by
  unfold rankMass
  rw [← Finset.sum_sub_distrib,Finset.sum_eq_single r]
  · simp
  · intro b _ ne
    by_cases l : r ≤ b
    · simp [l,show r+1 ≤ b by omega]
    · simp [l,show ¬r+1 ≤ b by omega]
  · simp [u]

theorem recover (n : ℕ) (h : ℕ → ℚ) (m : ℕ) (u : m < n) :
    decode n (law n h) m = h m := by
  have a : 0 < n := by omega
  rw [decode,recoverRank n h m u.le,recoverRank n h (m+1) u,jump n h m u]
  field_simp

theorem identifiable (n : ℕ) (h g : ℕ → ℚ) :
    (∀ s ≤ n, law n h s = law n g s) ↔ (∀ m < n, h m = g m) := by
  constructor
  · intro eq m u
    have e (r : ℕ) (l : r ≤ n) : extract n (law n h) r = extract n (law n g) r := by
      cases r with
      | zero => simp only [extract,scaled,eq 0 l]
      | succ r => simp only [extract,scaled,eq _ l,eq r (by omega)]
    have a : decode n (law n h) m = decode n (law n g) m := by
      rw [decode,decode,e m u.le,e (m+1) u]
    rwa [recover n h m u,recover n g m u] at a
  · intro eq s _
    have e (r : ℕ) : rankMass n h r = rankMass n g r := by
      unfold rankMass
      apply Finset.sum_congr rfl
      intro i hi
      rw [eq i (Finset.mem_range.mp hi)]
    simp only [law,e]

/-- After the last vacancy fills there are n-r hidden choices and two visible ones. -/
theorem immediate (n r : ℕ) (u : r ≤ n) :
    factor n r / denom n r = 2 / ((n:ℚ)+2-r) := by
  have h : (r:ℚ) ≤ n := by exact_mod_cast u
  have z : (n:ℚ)+1-r ≠ 0 := by linarith
  unfold factor denom
  field_simp

theorem waitStep (n r s : ℕ) (u : r < n) :
    factor n s / denom n r =
      ((n:ℚ)-r)/(n+2-r) * (factor n s / denom n (r+1)) := by
  have h : (r:ℚ) < n := by exact_mod_cast u
  have z : (n:ℚ)-r ≠ 0 := by linarith
  unfold denom
  push_cast
  rw [show (n:ℚ)+2-(r+1) = n+1-r by ring,show (n:ℚ)+1-(r+1) = n-r by ring]
  field_simp

/-- Wait for one distinguished site among m other eligible sites. -/
def firstRank : ℕ → ℕ → ℚ
  | m, 0 => 1 / ((m:ℚ)+1)
  | 0, _+1 => 0
  | m+1, r+1 => ((m:ℚ)+1)/(m+2) * firstRank m r

theorem uniformRank (m r : ℕ) :
    firstRank m r = if r ≤ m then 1 / ((m:ℚ)+1) else 0 := by
  induction r generalizing m with
  | zero => simp [firstRank]
  | succ r ih =>
    cases m with
    | zero => simp [firstRank]
    | succ m =>
      rw [firstRank,ih]
      simp only [Nat.succ_le_succ_iff,Nat.cast_succ]
      split
      · field_simp; ring
      · ring

/-- With k hidden sites still eligible, two visible sites can end the wait. -/
def remaining : ℕ → ℕ → ℚ
  | k, 0 => 2 / ((k:ℚ)+2)
  | 0, _+1 => 0
  | k+1, j+1 => ((k:ℚ)+1)/(k+3) * remaining k j

theorem remainingLaw (n r j : ℕ) (u : r+j ≤ n) :
    remaining (n-r) j = factor n (r+j) / denom n r := by
  induction j generalizing r with
  | zero =>
    rw [remaining,Nat.add_zero,immediate n r (by omega),Nat.cast_sub (by omega : r ≤ n)]
    ring
  | succ j ih =>
    have l : r < n := by omega
    rw [show n-r = (n-(r+1))+1 by omega,remaining,ih (r+1) (by omega),
      waitStep n r _ l,show r+1+j = r+(j+1) by omega,
      Nat.cast_sub (by omega : r+1 ≤ n)]
    push_cast
    ring

def mixture (n : ℕ) (h : ℕ → ℚ) (s : ℕ) :=
  ∑ r ∈ range (s+1), (∑ m ∈ range n, h m / n * firstRank m r) * remaining (n-r) (s-r)

theorem fromRecursions (n : ℕ) (h : ℕ → ℚ) (s : ℕ) (hs : s ≤ n) :
    mixture n h s = law n h s := by
  unfold mixture law
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  have le : r ≤ s := by simpa using hr
  have q : (∑ m ∈ range n, h m / n * firstRank m r) = rankMass n h r := by
    unfold rankMass
    apply Finset.sum_congr rfl
    intro m _
    rw [uniformRank]
    split <;> simp [div_eq_mul_inv,mul_assoc,mul_comm]
  rw [q,remainingLaw n r (s-r) (by omega),Nat.add_sub_of_le le]
  ring

end
end DeepThought.MetricLaw
