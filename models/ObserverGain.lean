import ObserverModes

noncomputable section
namespace DeepThought.ObserverGain
open Finset

-- g i bounds the magnitude from unit amplitude in mode i, uniformly in phase.
theorem finiteLimit {n : ℕ} (hn : 0 < n) (g : Fin n → ℝ) (B δ : ℝ)
    (budget : ∑ i, g i ^ 2 ≤ B) (visible : ∀ i, 2*δ < g i) (hd : 0 ≤ δ) :
    (n:ℝ) * (2*δ)^2 < B := by
  have : NeZero n := ⟨hn.ne'⟩
  have h := sum_lt_sum_of_nonempty (s := univ) univ_nonempty (fun i _ =>
    show (2*δ)^2 < g i ^ 2 by nlinarith [visible i])
  simpa using h.trans_le budget

-- No a priori cutoff or enumeration of the important modes is required.
theorem tailBudget (g : ℕ → ℝ) (B ε : ℝ) (pos : 0 < ε)
    (budget : ∀ s : Finset ℕ, ∑ i ∈ s, g i ^ 2 ≤ B) :
    ∃ core : Finset ℕ, ∀ s : Finset ℕ, Disjoint core s → ∑ i ∈ s, g i ^ 2 < ε := by
  let f := fun s : Finset ℕ => ∑ i ∈ s, g i ^ 2
  have b : BddAbove (Set.range f) := ⟨B, by rintro _ ⟨s,rfl⟩; exact budget s⟩
  have lower : sSup (Set.range f) - ε < sSup (Set.range f) := by linarith
  obtain ⟨_,⟨core,rfl⟩,hc⟩ := exists_lt_of_lt_csSup (Set.range_nonempty f) lower
  refine ⟨core,fun s h => ?_⟩
  have u := le_csSup b (Set.mem_range_self (f := f) (core ∪ s))
  change f (core ∪ s) ≤ _ at u
  have eq : f (core ∪ s) = f core + f s := sum_union h
  change f s < ε
  linarith

theorem silentSubspace {T : Type} (g : ℕ → ℝ) (B δ : ℝ) (hd : 0 < δ)
    (budget : ∀ s : Finset ℕ, ∑ i ∈ s, g i ^ 2 ≤ B) :
    ∃ core : Finset ℕ, ∀ s : Finset ℕ, Disjoint core s →
      ∀ (v : ℕ → ℝ) (r : ℕ → T → ℝ), (∑ i ∈ s, v i ^ 2) ≤ 1 →
      (∀ i t, |r i t| ≤ g i) → ∀ t, |∑ i ∈ s, v i * r i t| < δ := by
  obtain ⟨core,h⟩ := tailBudget g B (δ^2) (by positivity) budget
  refine ⟨core,fun s dis v r norm bound t => ?_⟩
  have a : (∑ i ∈ s, (r i t)^2) < δ^2 := by
    apply lt_of_le_of_lt _ (h s dis)
    apply sum_le_sum
    intro i _
    nlinarith [bound i t, abs_nonneg (r i t), sq_abs (r i t)]
  have c := sum_mul_sq_le_sq_mul_sq s v (fun i => r i t)
  have d := mul_le_of_le_one_left (sum_nonneg (s := s) (fun i _ => sq_nonneg (r i t))) norm
  have z := (c.trans d).trans_lt a
  nlinarith [sq_abs (∑ i ∈ s, v i * r i t), abs_nonneg (∑ i ∈ s, v i * r i t)]

end DeepThought.ObserverGain
