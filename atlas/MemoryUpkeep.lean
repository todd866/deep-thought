import Mathlib

namespace DeepThought.MemoryUpkeep

abbrev Word := Bool × Bool × Bool × Bool

def shift (w : Word) (b : Bool) : Word := (b, w.1, w.2.1, w.2.2.1)
def parity (w : Word) : Bool := w.1 ^^ w.2.1 ^^ w.2.2.1 ^^ w.2.2.2

theorem shifted (w : Word) (b : Bool) :
    parity (shift w (!b)) = !(parity (shift w b)) := by
  revert w b
  decide +kernel

-- One incorrectly timed sample is independent of the old masked digit.
theorem mistimed (w : Word) (z b : Bool) :
    (z ^^ parity (shift w (!b))) = !(z ^^ parity (shift w b)) := by
  rw [shifted]
  cases z <;> cases parity (shift w b) <;> rfl

-- A fresh disagreement word after damage gives four independent
-- parity errors before the disagreement has completely shifted out.
def errors (w : Word) : Word :=
  let u := shift w false
  let v := shift u false
  (parity w, parity u, parity v, parity (shift v false))

def recover (e : Word) : Word :=
  (e.2.2.2, e.2.2.1 ^^ e.2.2.2, e.2.1 ^^ e.2.2.1, e.1 ^^ e.2.1)

theorem fresh (w : Word) : recover (errors w) = w ∧ errors (recover w) = w := by
  revert w
  decide +kernel

theorem settled (w : Word) (a b c d : Bool) :
    shift (shift (shift (shift w a) b) c) d = (d,c,b,a) := rfl

structure Contact where
  n : ℕ
  hot : Bool
  queue : Word
  spare : Word

-- The sole unmatched bottom state exchanges the queue with a fair word.
-- The upper unmatched state holds. Outside the cap use the identity.
def maintain (L : ℕ) : Contact → Contact
  | ⟨0, false, w, v⟩ => ⟨0, false, v, w⟩
  | ⟨n+1, false, w, v⟩ =>
    if n < L then ⟨n, true, w, v⟩ else ⟨n+1, false, w, v⟩
  | ⟨n, true, w, v⟩ =>
    if n < L then ⟨n+1, false, w, v⟩ else ⟨n, true, w, v⟩

theorem reversible (L : ℕ) (s : Contact) : maintain L (maintain L s) = s := by
  obtain ⟨n,h,w,v⟩ := s
  cases h <;> cases n <;> simp only [maintain] <;> split_ifs <;> simp_all

theorem conserved (L : ℕ) (s : Contact) :
    (maintain L s).n + (maintain L s).hot.toNat = s.n + s.hot.toNat := by
  obtain ⟨n,h,w,v⟩ := s
  cases h <;> cases n <;> simp only [maintain] <;> split_ifs <;> rfl

theorem exposed (L : ℕ) (s : Contact) :
    (maintain L s).queue =
       if s.n = 0 ∧ s.hot = false then s.spare else s.queue := by
  obtain ⟨n,h,w,v⟩ := s
  cases h <;> cases n <;> simp [maintain] <;> split <;> rfl

def p : ℚ := 13/88
def up (r x : ℚ) := p * (r * (2/5) + (1-r)*(2/5)*(1-x))
def down (r x : ℚ) := p * (r * (3/5) + (1-r)*(3/5)*x)
def damage (r : ℚ) := p*r*(3/5)

theorem transition (r : ℚ) : down r (1/4) < up r (1/4) ↔ r < 3/7 := by
  unfold up down p
  constructor <;> intro h <;> linarith

theorem early_ratio (r : ℚ) : up r (1/2) = 2/3 * down r (1/2) := by
  unfold up down
  ring

theorem rates :
    up (1/4) (1/4) = p * (13/40) ∧ down (1/4) (1/4) = p * (21/80) ∧
    up (1/4) (1/2) = p * (1/4) ∧ down (1/4) (1/2) = p * (3/8) ∧
    damage (1/4) = p * (3/20) := by norm_num [up, down, damage, p]

-- Expected step minus five times the indicator of resampling to wrong parity.
theorem early_drift (floor top : ℚ) (ht : 0 ≤ top) :
    up (1/4) (1/2) * (1-top) - down (1/4) (1/2) * (1-floor)
       - 5 * floor * damage (1/4) / 2 ≤ -p/8 := by
  unfold up down damage p
  linarith

-- Hitting zero in the aligned walk. The ceiling can add a defect at
-- each step, bounded by one copy of the potential at the top.
def u := up (1/4) (1/4)
def d := down (1/4) (1/4)
def a : ℚ := 21/26

def hit (L : ℕ) : ℕ → ℕ → ℚ
  | 0, n => if n = 0 then 1 else 0
  | _+1, 0 => 1
  | t+1, n+1 => u * hit L t (min (n+2) L) + d * hit L t n +
                 (1-u-d) * hit L t (n+1)

theorem harmonic (n : ℕ) :
    u * a^(n+2) + d * a^n + (1-u-d)*a^(n+1) = a^(n+1) := by
  rw [pow_succ a (n+1), pow_succ a n]
  generalize a^n = x
  unfold u d up down p a
  ring

theorem potential (L t n : ℕ) (hn : n ≤ L) :
    hit L t n ≤ a^n + t * a^L := by
  have ha : 0 < a := by norm_num [a]
  have hu : 0 ≤ u := by norm_num [u, up, p]
  have hd : 0 ≤ d := by norm_num [d, down, p]
  have hr : 0 ≤ 1-u-d := by norm_num [u, d, up, down, p]
  induction t generalizing n with
  | zero =>
    simp only [hit, Nat.cast_zero, zero_mul, add_zero]
    split
    · subst n; simp
    · positivity
  | succ t ih =>
    cases n with
    | zero =>
      simp only [hit, pow_zero]
      exact le_add_of_nonneg_right (by positivity)
    | succ n =>
      have defect : u * a^(min (n+2) L) ≤ u * a^(n+2) + a^L := by
        by_cases h : n+2 ≤ L
        · rw [min_eq_left h]
          exact le_add_of_nonneg_right (by positivity)
        · rw [min_eq_right (by omega)]
          have huv : u ≤ 1 := by linarith
          exact le_trans (mul_le_of_le_one_left (by positivity) huv)
            (le_add_of_nonneg_left (by positivity))
      rw [hit, Nat.cast_succ]
      have h₁ := mul_le_mul_of_nonneg_left (ih _ (min_le_right (n+2) L)) hu
      have h₂ := mul_le_mul_of_nonneg_left (ih n (by omega)) hd
      have h₃ := mul_le_mul_of_nonneg_left (ih (n+1) hn) hr
      linarith only [h₁, h₂, h₃, defect, harmonic n]

theorem from_top (L t : ℕ) :
    hit L t L ≤ ((t:ℚ)+1)*a^L := by
  rw [add_mul, one_mul, add_comm]
  exact potential L t L le_rfl

-- Telescoping the one-step equations for a mature reader.
-- g i is the change in its expected time to damage from level i to i+1.
theorem mean_from_floor (L : ℕ) (b c s m : ℚ) (g : ℕ → ℚ)
    (hc : 0 < c) (floor : s*m = 1 + b*g 0)
    (step : ∀ i < L, c*g i = 1 + b*g (i+1)) (top : g L = 0) :
    s*m = ∑ i ∈ Finset.range (L+1), (b/c)^i := by
  have recu (n : ℕ) (h : n ≤ L) :
      s*m = (∑ i ∈ Finset.range (n+1), (b/c)^i) + (b/c)^n*b*g n := by
    induction n with
    | zero => simpa using floor
    | succ n ih =>
      rw [ih (by omega), Finset.sum_range_succ _ (n+1), pow_succ]
      have aux := step n h
      calc
        _ = (∑ i ∈ Finset.range (n+1), (b/c)^i) +
            (b/c)^n*(b/c)*(c*g n) := by field_simp
        _ = _ := by rw [aux]; ring
  simpa [top] using recu L le_rfl

theorem start_margin :
    let n : ℚ := 262144
    let gap := n*(p/16) - 320
    0 < gap ∧ 8 < gap^2/(2*n) ∧
      1/10 < (1-p)^4 * (5/26 - (3/8)^8) ∧
      (512:ℕ)*(262144+4)+4 < 135000000 := by
  norm_num [p]

theorem comparison_margin :
    let n : ℚ := 99000000000
    let gap := n*(7/15)*p/8 - 320 - 5*150000000
    0 < gap ∧ 5000 < 2*gap^2/(36*n) ∧
      40 < 2*((720000000:ℚ)*(7/15)-135000000)^2/720000000 := by
  norm_num [p]

set_option exponentiation.threshold 600 in
theorem ceiling_margin :
    ((100000000000:ℚ)+1)*a^320 < 1/10^18 ∧
    (9/10:ℚ)^512 < 1/10^22 := by
  norm_num [a]

end DeepThought.MemoryUpkeep
