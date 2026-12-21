import PhaseAvoidance
namespace DeepThought.PhaseTriples
open DeepThought.PhaseAvoidance DeepThought.FastPhase DeepThought.SpacedPhase
noncomputable section

abbrev Tests (d : ℕ) := Fin d × Fin d × Bool
def probes (d i : ℕ) (v : Fin i → ℝ) (b : Tests d) : ℝ :=
  let get (j : Fin d) := if h : j.val < i then v ⟨j.val,h⟩ else 0
  if b.2.2 then 2 * get b.1 - get b.2.1 else (get b.1 + get b.2.1)/2

def clear (r x y z : ℝ) :=
  r ≤ |x+y-2*z| ∧ r ≤ |x+z-2*y| ∧ r ≤ |y+z-2*x|

theorem initial {i j k l : ℕ} (a : i < j) (b : j < k) (c : k < l) :
    clear (mesh l / 2) (speed 10 i) (speed 10 j) (speed 10 k) := by
  have p : 0 < mesh l := by unfold mesh; positivity
  have u : mesh l ≤ mesh (k+1) :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) c)
  have v := smaller (show j+1 < k+1 by omega)
  have w := smaller (show i+1 < j+1 by omega)
  unfold clear speed
  rw [ite_eq_right (show j ≠ 0 by omega),ite_eq_right (show k ≠ 0 by omega)]
  push_cast
  unfold mesh at *
  split
  · refine ⟨le_trans ?_ (le_abs_self _),le_trans ?_ (neg_le_abs _),le_trans ?_ (le_abs_self _)⟩ <;> linarith
  · refine ⟨le_trans ?_ (le_abs_self _),le_trans ?_ (le_abs_self _),le_trans ?_ (neg_le_abs _)⟩ <;> linarith

theorem triples (d : ℕ) :
    ∃ f : ℕ → ℝ, (∀ n : ℕ, ‖n • wave f d‖ < 1 / 10 ↔ 10^d ∣ n) ∧
      (∀ i < d, 1/10 ≤ f i ∧ f i ≤ 12/100) ∧
      (∀ i j : ℕ, i < j → j < d → mesh (level (Tests d)) / 2 ≤ |f i - f j|) ∧
      ∀ i j k : ℕ, i < j → j < k → k < d →
        clear (mesh (level (Tests d)) / 2) (f i) (f j) (f k) := by
  obtain ⟨f,start,good⟩ := design (probes d) d
  refine ⟨f,schedule f start (fun i l h => (good i l h).1),?_,?_,?_⟩
  · exact bounded f start (fun i l h => (good i l h).1)
  · intro i j a b
    by_cases h : j < level (Tests d)
    · have g := gaps (k := level (Tests d)) (by unfold level depth; omega) a
      have l := lt_trans a h
      simp only [freq,ite_eq_left h,ite_eq_left l,add_zero] at g
      rw [start i l,start j h]
      have p : 0 < mesh (level (Tests d)) := by unfold mesh; positivity
      linarith
    · have g := (good j b (le_of_not_gt h)).2 (⟨i,by omega⟩,⟨i,by omega⟩,true)
      simp [probes,history,a] at g
      rw [abs_sub_comm]
      convert g using 2
      ring
  · intro i j k a b c
    by_cases h : k < level (Tests d)
    · rw [start i (by omega),start j (by omega),start k h]
      exact initial a b h
    have t := (good k c (le_of_not_gt h)).2
    have x := t (⟨i,by omega⟩,⟨j,by omega⟩,false)
    have y := t (⟨j,by omega⟩,⟨i,by omega⟩,true)
    have z := t (⟨i,by omega⟩,⟨j,by omega⟩,true)
    simp only [probes,history,show i < k by omega,b,↓reduceDIte,↓reduceIte,Bool.false_eq_true] at x y z
    unfold clear
    rw [show f i + f j - 2*f k = -2*(f k - (f i + f j)/2) by ring,abs_mul,
      show f i + f k - 2*f j = f k - (2*f j - f i) by ring,
      show f j + f k - 2*f i = f k - (2*f i - f j) by ring]
    refine ⟨?_,y,z⟩
    rw [abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [abs_nonneg (f k - (f i + f j)/2)]
end
end DeepThought.PhaseTriples
