import PulseRank
namespace DeepThought.RankNoise
open DeepThought.PulseRank DeepThought.PulseBox Real
noncomputable section

theorem floorSin {d x : ℝ} (hd : 0 ≤ d) (lo : d ≤ x) (hi : x ≤ π-d) :
    sin d ≤ sin x := by
  by_cases h : x ≤ π/2
  · exact strictMonoOn_sin.monotoneOn ⟨by linarith [pi_pos],by linarith⟩
      ⟨by linarith [pi_pos],h⟩ lo
  · rw [← sin_pi_sub x]
    exact strictMonoOn_sin.monotoneOn ⟨by linarith [pi_pos],by linarith⟩
      ⟨by linarith [pi_pos],by linarith⟩ (by linarith)

theorem signGuard {d t y : ℝ} (hd : 0 ≤ d) (j i : ℕ) (hj : j < 12) (hi : i < 11)
    (ht : |t - centre j| ≤ π/24-d) (hy : |y - signal t i| < sin d) :
    0 < y ↔ i < j := by
  unfold signal at hy
  unfold centre at ht
  obtain ⟨l,u⟩ := abs_le.mp ht
  obtain ⟨v,w⟩ := abs_lt.mp hy
  have J : (j:ℝ) ≤ 11 := by exact_mod_cast Nat.le_of_lt_succ hj
  have I : (i:ℝ) ≤ 10 := by exact_mod_cast Nat.le_of_lt_succ hi
  have a := mul_le_mul_of_nonneg_right J pi_pos.le
  have b := mul_le_mul_of_nonneg_right I pi_pos.le
  have p := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) pi_pos.le
  have q := mul_nonneg (Nat.cast_nonneg (α := ℝ) i) pi_pos.le
  constructor
  · intro h
    by_contra! bad
    have g := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr bad : (j:ℝ) ≤ i) pi_pos.le
    have z := floorSin (x := -(t - (i+1:ℝ)*(π/12))) hd (by linarith) (by linarith [pi_pos])
    rw [sin_neg] at z
    linarith
  · intro h
    have g : (i:ℝ)+1 ≤ j := by exact_mod_cast h
    have k := mul_le_mul_of_nonneg_right g pi_pos.le
    have z := floorSin (x := t - (i+1:ℝ)*(π/12)) hd (by linarith) (by linarith [pi_pos])
    linarith

abbrev Samples := Fin 2 → ℕ → ℝ

def readout (s : Samples) : Fin 128 :=
  ⟨(12 * rank (s 0) + rank (s 1)) % 128, by omega⟩

def Possible (a : Fin 128) (d η : ℝ) (s : Samples) : Prop :=
  ∃ t : Times 2, (∀ k, |t k - write a k| ≤ π/24-d) ∧
    ∀ k i, i < 11 → |s k i - signal (t k) i| < η

theorem recover (a : Fin 128) {d : ℝ} (hd : 0 ≤ d) (s : Samples)
    (hs : Possible a d (sin d) s) : readout s = a := by
  obtain ⟨t,ht,hy⟩ := hs
  have counts (k : Fin 2) : rank (s k) = digit a k := by
    have e : (Finset.range 11).filter (fun i => 0 < s k i) = Finset.range (digit a k) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      have g := limit a k
      have m (hi : i < 11) := signGuard hd _ i g hi (ht k) (hy k i hi)
      exact ⟨fun h => (m h.1).mp h.2, fun h => ⟨by omega, (m (by omega)).mpr h⟩⟩
    rw [rank,e,Finset.card_range]
  apply Fin.ext
  simp [readout,counts,digit]
  omega

theorem collision {d η : ℝ} (hd : 0 ≤ d) (hu : d ≤ π/24) (he : sin d < η) :
    ∃ s, Possible 0 d η s ∧ Possible 1 d η s := by
  have pos := sin_nonneg_of_nonneg_of_le_pi hd (by linarith [pi_pos])
  let s : Samples := fun k i => if k = 0 then signal (centre 0) i
    else signal (π/12) i * cos d
  have near (x : ℝ) : |cos x * sin d| < η := by
    rw [abs_mul,abs_of_nonneg pos]
    exact lt_of_le_of_lt (mul_le_of_le_one_left pos (abs_cos_le_one x)) he
  have left (i : ℕ) : |signal (π/12) i * cos d - signal (π/12-d) i| < η := by
    unfold signal
    rw [show π/12-d-(i+1:ℝ)*(π/12) = π/12-(i+1:ℝ)*(π/12)-d by ring, sin_sub _ d,
      sub_sub_cancel]
    exact near _
  have right (i : ℕ) : |signal (π/12) i * cos d - signal (π/12+d) i| < η := by
    unfold signal
    rw [show π/12+d-(i+1:ℝ)*(π/12) = π/12-(i+1:ℝ)*(π/12)+d by ring, sin_add,
      sub_add_cancel_left, abs_neg]
    exact near _
  refine ⟨s, ⟨![centre 0,π/12-d],?_,?_⟩, ⟨![centre 0,π/12+d],?_,?_⟩⟩
  · intro k
    fin_cases k <;> rw [abs_le] <;> constructor <;> norm_num [write,digit,centre] <;> linarith
  · intro k i _
    fin_cases k
    · simp [s]; linarith
    · exact left i
  · intro k
    fin_cases k <;> rw [abs_le] <;> constructor <;> norm_num [write,digit,centre] <;> linarith
  · intro k i _
    fin_cases k
    · simp [s]; linarith
    · exact right i

theorem sharp {d η : ℝ} (hd : 0 ≤ d) (hu : d ≤ π/24) :
    (∃ D : Samples → Fin 128, ∀ a s, Possible a d η s → D s = a) ↔ η ≤ sin d := by
  constructor
  · rintro ⟨D,h⟩
    by_contra! e
    obtain ⟨s,p,q⟩ := collision hd hu e
    exact (by decide : (0 : Fin 128) ≠ 1) ((h _ s p).symm.trans (h _ s q))
  · intro h
    refine ⟨readout, fun a s hs => recover a hd s ?_⟩
    obtain ⟨t,ht,hy⟩ := hs
    exact ⟨t,ht,fun k i hi => lt_of_lt_of_le (hy k i hi) h⟩

end
end DeepThought.RankNoise
