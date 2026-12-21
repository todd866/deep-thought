import PulseBox
namespace DeepThought.PulseRank
open DeepThought.PulseBox Real
noncomputable section

def centre (j : ℕ) : ℝ := (2*j+1:ℝ)*(π/24)
def signal (t : ℝ) (i : ℕ) := sin (t - (i+1:ℝ)*(π/12))
def rank (s : ℕ → ℝ) := ((Finset.range 11).filter (fun i => 0 < s i)).card

theorem phase (j i : ℕ) (hj : j < 12) (hi : i < 11)
    (t : ℝ) (ht : |t - centre j| < π/24) :
    0 < signal t i ↔ i < j := by
  unfold signal
  unfold centre at ht
  obtain ⟨l,u⟩ := abs_lt.mp ht
  have J : (j:ℝ) ≤ 11 := by exact_mod_cast Nat.le_of_lt_succ hj
  have I : (i:ℝ) ≤ 10 := by exact_mod_cast Nat.le_of_lt_succ hi
  have a := mul_le_mul_of_nonneg_right J pi_pos.le
  have b := mul_le_mul_of_nonneg_right I pi_pos.le
  have p := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) pi_pos.le
  have q := mul_nonneg (Nat.cast_nonneg (α := ℝ) i) pi_pos.le
  constructor
  · intro h
    by_contra! bad
    have w := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr bad : (j:ℝ) ≤ i) pi_pos.le
    exact (sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [pi_pos]) (by linarith [pi_pos])).not_gt h
  · intro h
    have g : (i:ℝ)+1 ≤ j := by exact_mod_cast h
    have w := mul_le_mul_of_nonneg_right g pi_pos.le
    exact sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])

theorem count (j : ℕ) (hj : j < 12) (t : ℝ) (ht : |t - centre j| < π/24) :
    rank (signal t) = j := by
  have e : (Finset.range 11).filter (fun i => 0 < signal t i) = Finset.range j := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => (phase j i hj h.1 t ht).mp h.2, fun h =>
      ⟨by omega, (phase j i hj (by omega) t ht).mpr h⟩⟩
  rw [rank,e,Finset.card_range]

def digit (a : Fin 128) (i : Fin 2) : ℕ :=
  if i = 0 then a.val / 12 else a.val % 12

def write (a : Fin 128) : Times 2 := fun i => centre (digit a i)
def decode (t : Times 2) : Fin 128 :=
  ⟨(12 * rank (signal (t 0)) + rank (signal (t 1))) % 128, by omega⟩

theorem limit (a : Fin 128) (i : Fin 2) : digit a i < 12 := by
  unfold digit
  split <;> omega

theorem robust : Robust π (π/24) write decode := by
  refine ⟨by positivity, ?_, ?_⟩
  · intro a i
    have h : (digit a i:ℝ) ≤ 11 := by exact_mod_cast Nat.le_of_lt_succ (limit a i)
    unfold write centre
    constructor <;> linarith [mul_le_mul_of_nonneg_right h pi_pos.le,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) (digit a i)) pi_pos.le]
  · intro a t ht
    apply Fin.ext
    simp only [decode, count _ (limit a 0) _ (ht 0), count _ (limit a 1) _ (ht 1)]
    simp [digit]
    omega

-- Oriented area of a reference vector and a follower, sampled at readout.
def area (θ φ : ℝ) := cos θ * sin φ - sin θ * cos φ

def relative (θ t : ℝ) (i : ℕ) :=
  area (θ + (i+1:ℝ)*(π/12)) (θ+t)

theorem invariant (θ t : ℝ) : relative θ t = signal t := by
  funext i
  unfold relative area signal
  rw [show t - (i+1:ℝ)*(π/12) = (θ+t) - (θ + (i+1:ℝ)*(π/12)) by ring, sin_sub]
  ring

def moving (θ t : Times 2) : Fin 128 :=
  ⟨(12 * rank (relative (θ 0) (t 0)) + rank (relative (θ 1) (t 1))) % 128, by omega⟩

theorem drifting (θ : Times 2) : Robust π (π/24) write (moving θ) := by
  have e : moving θ = decode := by
    funext t
    simp only [moving, invariant, decode]
  rw [e]
  exact robust

theorem optimal (r : ℝ) (c : Fin 128 → Times 2) (D : Times 2 → Fin 128)
    (h : Robust π r c D) : r ≤ π/24 := by
  by_contra! e
  have u := PulseBox.capacity h 11 (by push_cast; linarith)
  norm_num at u

end
end DeepThought.PulseRank
