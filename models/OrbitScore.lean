import OrbitStay
import Mathlib.Tactic.Ring

/-! A continuous countdown. A visit to the zero set resets the score. -/
namespace DeepThought.OrbitScore
open Function Set OrbitStay
noncomputable section
variable {X : Type*} {T : X → X} {p : X → ℝ}

def score (T : X → X) (p : X → ℝ) : ℕ → X → ℝ
  | 0, _ => 0
  | n+1, x => p x * (1 + score T p n (T x))

theorem continuous_score [TopologicalSpace X] (c : Continuous T) (cp : Continuous p)
    (n : ℕ) : Continuous (score T p n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact cp.mul (continuous_const.add (ih.comp c))

theorem nonneg (hp : ∀ x, 0 ≤ p x) (n : ℕ) (x : X) : 0 ≤ score T p n x := by
  induction n generalizing x with
  | zero => exact le_rfl
  | succ n ih => exact mul_nonneg (hp x) (add_nonneg zero_le_one (ih _))

theorem diff (n : ℕ) (x : X) :
    score T p (n+2) x - score T p (n+1) x =
    p x * (score T p (n+1) (T x) - score T p n (T x)) := by
  simp only [score]
  ring

/-- An extra step contributes at most one, with equality only for an unbroken run. -/
theorem increment (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (n : ℕ) (x : X) :
    score T p (n+1) x - score T p n x ≤ 1 ∧
    (score T p (n+1) x - score T p n x = 1 → ∀ i ≤ n, p (T^[i] x) = 1) := by
  induction n generalizing x with
  | zero => simp [score, (hp x).2]
  | succ n ih =>
    rw [diff]
    obtain ⟨bound,full⟩ := ih (T x)
    have b := mul_le_mul_of_nonneg_left bound (hp x).1
    rw [mul_one] at b
    refine ⟨b.trans (hp x).2, fun eq => ?_⟩
    have one := le_antisymm (hp x).2 (eq ▸ b : (1:ℝ) ≤ p x)
    rw [one,one_mul] at eq
    rintro (_|i) hi
    · exact one
    · exact full eq i (Nat.le_of_succ_le_succ hi)

theorem countdown [TopologicalSpace X] [T2Space X] (c : Continuous T)
    {A : Set X} (k : IsCompact A) (out : ¬ Holds T A)
    (cp : Continuous p) (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (peak : ∀ x, p x = 1 ↔ x ∈ A) :
    ∃ v : C(X,ℝ), (∀ x, 0 ≤ v x) ∧ (∀ x, p x = 0 → v x = 0) ∧
      ∀ x ∈ A, v (T x) < v x := by
  obtain ⟨N,leave⟩ := escape c k out
  refine ⟨⟨score T p (N+1), continuous_score c cp _⟩,
    nonneg (fun x => (hp x).1) _ , ?_, ?_⟩
  · intro x hx
    change p x * (1 + score T p N (T x)) = 0
    rw [hx,zero_mul]
  intro x hx
  change score T p (N+1) (T x) < p x * (1 + score T p N (T x))
  rw [(peak x).mpr hx,one_mul,← sub_lt_iff_lt_add]
  obtain ⟨b,e⟩ := increment (T := T) hp N (T x)
  obtain ⟨i,hi,miss⟩ := leave (T x)
  exact lt_of_le_of_ne b (fun eq => miss ((peak _).mp (e eq i hi)))

end
end DeepThought.OrbitScore
