import PhaseSamples

/-! A sharp uniform test for the winding of a closed sampled trace.
The two ambiguous paths differ by one turn. Their first increments
are opposite and all their remaining increments are constant. -/
namespace DeepThought.PhaseAlias
open PhaseSamples
noncomputable section

def broken (a b c : ℝ) : Trace
  | 0 => a
  | i+1 => a + b + i*c

theorem piece {a b c B : ℝ} {n : ℕ} {k : ℤ}
    (first : |b| ≤ B) (rest : |c| ≤ B) (close : b + (n:ℝ)*c = k) :
    Track (n+1) B (broken a b c) k := by
  constructor
  · intro i _
    cases i with
    | zero => simpa [broken] using first
    | succ i =>
      rw [show broken a b c (i+1+1) - broken a b c (i+1) = c by
        simp only [broken,Nat.cast_add,Nat.cast_one]; ring]
      exact rest
  · simp only [broken]
    linarith

theorem ambiguity {n : ℕ} {B δ : ℝ} (hn : 0 < n)
    (nonneg : 0 ≤ δ) (size : 1 ≤ ((n:ℝ)+1)*B) (cross : 1/2 ≤ B + 2*δ) :
    ¬ Determines (n+1) B δ := by
  have N : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have np : 0 < (n:ℝ) := by linarith
  have bp : 0 < B := by nlinarith
  let b := min B (1/2)
  let e := (1/2-b)/2
  have bh : b ≤ 1/2 := min_le_right _ _
  have bB : b ≤ B := min_le_left _ _
  have pos : 0 ≤ b := le_min bp.le (by norm_num)
  have hp : 0 ≤ e := by unfold e; linarith
  have he : e ≤ δ := by
    unfold e b
    rcases le_total B (1/2) with l|l
    · rw [min_eq_left l]; linarith
    · rw [min_eq_right l]; linarith
  have endpart : 1-b ≤ n*B := by
    unfold b
    rcases le_total B (1/2) with l|l
    · rw [min_eq_left l]; nlinarith
    · rw [min_eq_right l]; nlinarith
  let x := broken e b ((1-b)/n)
  let y := broken (-e) (-b) (b/n)
  have hx : Track (n+1) B x 1 := by
    apply piece
    · rwa [abs_of_nonneg pos]
    · rw [abs_of_nonneg (div_nonneg (by linarith) np.le),div_le_iff₀ np,mul_comm]
      exact endpart
    · rw [mul_div_cancel₀ _ np.ne',Int.cast_one]; ring
  have hy : Track (n+1) B y 0 := by
    apply piece
    · rwa [abs_neg,abs_of_nonneg pos]
    · rw [abs_of_nonneg (div_nonneg pos np.le),div_le_iff₀ np]
      nlinarith
    · rw [mul_div_cancel₀ _ np.ne',Int.cast_zero]; ring
  have matchable : ∀ i ≤ n+1, ∃ m : ℤ, |x i - y i - m| ≤ 2*δ := by
    intro i hi
    cases i with
    | zero =>
      refine ⟨0,?_⟩
      simp only [x,y,broken,Int.cast_zero,abs_le]
      constructor <;> linarith
    | succ j =>
      have hj : (j:ℝ) ≤ n := by exact_mod_cast Nat.le_of_succ_le_succ hi
      have u : 0 ≤ (j:ℝ)/n := by positivity
      have v : (j:ℝ)/n ≤ 1 := (div_le_one np).mpr hj
      refine ⟨1,?_⟩
      rw [show x (j+1) - y (j+1) - (↑(1:ℤ):ℝ) = -2*e + 4*e*((j:ℝ)/n) by
        simp only [x,y,broken,e,Int.cast_one]; ring,abs_le]
      constructor <;> nlinarith
  obtain ⟨r,left,right⟩ := shared matchable
  intro h
  exact one_ne_zero (h x y r 1 0 hx hy left right)

theorem sharp {q : ℕ} {B δ : ℝ} (hB : 0 ≤ B) (he : 0 ≤ δ) :
    Determines q B δ ↔ q*B < 1 ∨ B + 2*δ < 1/2 := by
  refine ⟨fun good => ?_,safe hB⟩
  by_contra! bad
  rcases q with _ | n
  · have h := bad.1
    norm_num at h
  cases n with
  | zero =>
    have big : 1 ≤ B := by simpa using bad.1
    have a : Track 1 B (broken 0 1 0) 1 :=
      piece (by simpa using big) (by simpa using hB) (by norm_num)
    have b : Track 1 B (broken 0 0 0) 0 :=
      piece (by simpa using hB) (by simpa using hB) (by norm_num)
    have clash : ∀ i ≤ 1, ∃ m : ℤ, |broken 0 1 0 i - broken 0 0 0 i - m| ≤ 2*δ := by
      intro i hi
      rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
      · exact ⟨0,by simp [broken]; linarith⟩
      · exact ⟨1,by simp [broken]; linarith⟩
    obtain ⟨r,left,right⟩ := shared clash
    exact one_ne_zero (good _ _ r _ _ a b left right)
  | succ n => exact ambiguity (Nat.succ_pos n) he (by simpa using bad.1) bad.2 good

end
end DeepThought.PhaseAlias
