import Mathlib

namespace DeepThought.WiringVote

-- True denotes the negative sign. Tape lists here run newest first.
def signSum : List Bool → ℤ
  | [] => 0
  | b::xs => (if b then -1 else 1) + signSum xs

def history (parity : Bool) : List Bool → List Bool
  | [] => []
  | c::cs => ((!parity) ^^ c) :: history (!parity) cs

theorem history_flip (s : Bool) (t : List Bool) :
    signSum (history (!s) t) = - signSum (history s t) := by
  induction t generalizing s with
  | nil => simp [history,signSum]
  | cons c t ih =>
    simp only [history,signSum,ih (!s)]; cases c <;> cases s <;> simp <;> omega

def vote (t : List Bool) : Bool := decide (signSum (history false t) < 0)

theorem sign_vote (s : Bool) (t : List Bool)
    (odd : signSum (history false t) ≠ 0) :
    decide (signSum (history s t) < 0) = (s ^^ vote t) := by
  cases s
  · simp [vote]
  · have e := history_flip false t
    simp only [Bool.not_false] at e
    rw [e]
    rcases lt_or_gt_of_ne odd with neg|pos
    · simp [vote, neg, neg.le]
    · simp [vote, pos, pos.not_gt]

theorem push_colour (s c : Bool) (middle : List Bool) :
    history (!s) (c :: middle) = (s ^^ c) :: history s middle := by
  simp [history]

theorem driven (s q : Bool) (t : List Bool)
    (odd : signSum (history false t) ≠ 0) :
    (s ^^ (vote t ^^ q)) = (decide (signSum (history s t) < 0) ^^ q) := by
  rw [sign_vote s t odd, Bool.xor_assoc]

-- One unequal-rail encounter. Slot is oldest on input, newest on output.
-- The rail bit denotes which of two equal-gap rails has the excitation.
structure Port (S : Type) where
  wiring : S
  middle : List Bool
  slot : Bool
  rail : Bool

variable {S : Type} (move : Bool → Equiv.Perm S)

def forward (v : Port S) : Port S :=
  let c := vote (v.middle ++ [v.slot]) ^^ v.rail
  ⟨move c v.wiring, v.middle, c, v.slot⟩

def undo (v : Port S) : Port S :=
  ⟨(move v.slot).symm v.wiring, v.middle, v.rail,
    vote (v.middle ++ [v.rail]) ^^ v.slot⟩

theorem round_trip (v : Port S) :
    undo move (forward move v) = v ∧ forward move (undo move v) = v := by
  simp [forward, undo]

theorem rail_energy (v : Port S) :
    (forward move v).rail.toNat + (!(forward move v).rail).toNat =
    v.rail.toNat + (!v.rail).toNat := by
  simp only [forward]
  cases v.rail <;> cases v.slot <;> rfl

-- Unnormalised probability of a particular signed word with k pluses.
def mass (r k : ℕ) := 3 ^ max k (2*r+1-k)
def up (r k : ℕ) := if r < k then 3 else 1

theorem prefix_balance (r k : ℕ) (hk : k ≤ 2*r) :
    mass r k * up r k = mass r (k+1) * (4-up r (k+1)) := by
  unfold mass up
  rcases lt_trichotomy k r with h|h|h
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), max_eq_right (by omega),
        max_eq_right (by omega), show 2*r+1-k = (2*r+1-(k+1))+1 by omega, pow_succ]
    simp
  · subst k
    simp [show 2*r+1-r=r+1 by omega, show 2*r+1-(r+1)=r by omega]
  · rw [ite_eq_left h, ite_eq_left (by omega), max_eq_left (by omega),
        max_eq_left (by omega), pow_succ]
    simp

theorem sign_symmetry (r k : ℕ) (h : k ≤ 2*r+1) :
    mass r (2*r+1-k) = mass r k := by
  unfold mass
  rw [show 2*r+1-(2*r+1-k) = k by omega, max_comm]

-- At offset t the two block paths have a positive gap precisely
-- when the old suffix plus the new prefix has a strict majority.
theorem ordered_paths (y k r a b : ℤ) :
    y+a < y+(k-r)+b ↔ r < k-a+b := by omega

-- Opposite six-step circuits return the switches to the same positions.
theorem opposite_instructions :
    vote [true,false,true] = false ∧ vote [false,true,false] = true := by decide

theorem failure_union (fresh cross fail progress : ℚ)
    (a : 845/1000 ≤ fresh) (b : cross ≤ 1/1000)
    (c : fail ≤ 1/25) (survive : fresh - 50*cross - fail ≤ progress) :
    3/4 < progress := by linarith

theorem trap (A₁ A₃ A₂₅ : ℚ) (h : 0 ≤ A₁) (i : A₁ ≤ 1/100)
    (j : A₃ ≤ (27/32)^25) (k : 3/4 < A₂₅) :
    97*(1+A₃) < 99*(1+A₁) ∧ 99*(1+A₁) < 75*(1+A₂₅) := by
  constructor <;> linarith

theorem upgrade (B m A A' : ℚ) :
    (B-m)*(1+A) < (B-m-2)*(1+A') ↔ 2*(1+A) < (B-m-2)*(A'-A) := by
  constructor <;> intro h <;> nlinarith

theorem exposure (p : ℚ) :
    4*(p*(1-p)) = 1-4*((2*p-1)/2)^2 := by ring

-- Evaluate integer tails without exponential recursion for Nat.choose.
def entry (m i : ℕ) :=
  m.factorial / (i.factorial * (m-i).factorial)

theorem entry_eq (m i : ℕ) (h : i ≤ m) : entry m i = m.choose i :=
  (Nat.choose_eq_factorial_div_factorial h).symm

def tail (m limit : ℕ) : ℕ :=
  ((List.range limit).map (fun i => entry m i * 3^i)).sum

set_option maxRecDepth 4000 in
theorem preparation_values :
    tail 25 13 = 3794787166756 ∧ entry 25 12 = 5200300 ∧
    entry 24 12 = 2704156 ∧
    tail 75 50 = 56035806109513697961176084837917989803610760 := by
  decide +kernel

theorem numerical_margins :
    let c : ℚ := 1 - (tail 25 13 : ℚ)/4^25
    let stay := c - ((entry 25 12 : ℚ)/2^25)*(c-3^13/2^26)
    845/1000 ≤ stay ∧ (entry 24 12 : ℚ)*(3/16)^13 ≤ 1/1000 ∧
    (tail 75 50 : ℚ)/4^75 ≤ 1/25 ∧ (3/4 : ℚ)^75 ≤ 1/100 := by
  obtain ⟨h,i,j,k⟩ := preparation_values
  norm_num [h,i,j,k]

end DeepThought.WiringVote
