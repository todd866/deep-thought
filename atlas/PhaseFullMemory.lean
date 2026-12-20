import PhaseRewire

namespace DeepThought.PhaseFullMemory
open DeepThought.PhasePairLatch DeepThought.PhaseSyndrome DeepThought.PhaseWordFlow
open DeepThought.PhaseRewire DeepThought.PhaseFractal DeepThought.PhaseProbe
noncomputable section
variable {ι α : Type} [DecidableEq ι] [Fintype ι] [MetricSpace α]

def agree (x y : ι → Word) (n : ℤ) := ∀ i, x i n = y i n

omit [Fintype ι] in
theorem gate (σ : Equiv.Perm ι) (s : Finset ι) {x y : ι → Word} (n : ℤ)
    (h : agree x y n) (a : n = 0 ∨ n = 1 → agree x y 0 ∧ agree x y 1) :
    agree (fire σ s x) (fire σ s y) n := by
  intro i
  by_cases b : n = 0 ∨ n = 1
  · obtain ⟨u,v⟩ := a b
    by_cases t : i ∈ s <;> simp [fire,t,PhasePairLatch.pulse,b,delta,u (σ i),v (σ i),h i]
  · by_cases t : i ∈ s <;> simp [fire,t,PhasePairLatch.pulse,b,h i]

theorem forward (σ : Equiv.Perm ι) {x y : ι → Word}
    (h : ∀ n, 0 ≤ n → agree x y n) (k : ℕ) :
    ∀ n : ℤ, -(k:ℤ) ≤ n → agree ((network σ ^ k) x) ((network σ ^ k) y) n := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    intro n hn
    rw [pow_succ',Equiv.Perm.mul_apply,Equiv.Perm.mul_apply]
    exact gate σ Finset.univ (n+1) (ih _ (by omega))
      (fun _ => ⟨ih 0 (by omega),ih 1 (by omega)⟩)

theorem backward (σ : Equiv.Perm ι) {x y : ι → Word}
    (h : ∀ n, n ≤ 0 → agree x y n) (k : ℕ) :
    ∀ n : ℤ, n ≤ k → agree (((network σ).symm ^ k) x) (((network σ).symm ^ k) y) n := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    intro n hn
    rw [pow_succ',Equiv.Perm.mul_apply,Equiv.Perm.mul_apply]
    have t (m : ℤ) (hm : m ≤ k+1) :
        agree (move (((network σ).symm ^ k) x) (-1))
          (move (((network σ).symm ^ k) y) (-1)) m := ih (m+ -1) (by omega)
    exact gate σ Finset.univ n (t n (by omega)) (fun _ => ⟨t 0 (by omega),t 1 (by omega)⟩)

omit [DecidableEq ι] in
theorem close (x y : ι → Word) (k : ℕ)
    (h : ∀ n : ℤ, -(k:ℤ) ≤ n → n ≤ k → agree x y n) :
    dist (state x) (state y) ≤ 1/8*(1/63:ℝ)^k := by
  apply (dist_pi_le_iff (by positivity)).mpr
  intro i
  apply diameter
  funext j
  exact h ((j.val:ℤ)-k) (by omega) (by omega) i

abbrev Population (ι : Type) := ι → PhaseDriver.State

omit [DecidableEq ι] in
theorem sameLimit (f : Population ι → α) (hc : ContinuousOn f (Set.range state))
    (g : Equiv.Perm (ι → Word)) (hf : ∀ x, f (state (g x)) = f (state x))
    (x y : ι → Word)
    (h : ∀ k : ℕ, ∀ n : ℤ, -(k:ℤ) ≤ n → n ≤ k → agree ((g ^ k) x) ((g ^ k) y) n) :
    f (state x) = f (state y) := by
  have iter (z : ι → Word) (k : ℕ) : f (state ((g ^ k) z)) = f (state z) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ',Equiv.Perm.mul_apply,hf,ih]
  have c : Continuous (state (ι := ι)) :=
    continuous_pi fun i => PhaseCantor.continuousSeed.comp (continuous_apply i)
  have u := (isCompact_range c).uniformContinuousOn_of_continuous hc
  by_contra ne
  obtain ⟨δ,hδ,t⟩ := Metric.uniformContinuousOn_iff.mp u _ (dist_pos.mpr ne)
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1/63:ℝ) < 1)
  have e := close _ _ k (h k)
  have r := t _ ⟨(g ^ k) x,rfl⟩ _ ⟨(g ^ k) y,rfl⟩ (by linarith)
  rw [iter,iter] at r
  exact lt_irrefl _ r

theorem present (σ : Equiv.Perm ι) (f : Population ι → α)
    (hc : ContinuousOn f (Set.range state))
    (hf : ∀ x, f (state (network σ x)) = f (state x))
    (x y : ι → Word) (h : column x = column y) : f (state x) = f (state y) := by
  let z : ι → Word := fun i n => if 0 ≤ n then x i n else y i n
  have a (n : ℤ) (hn : 0 ≤ n) : agree x z n := fun i => by simp [z,hn]
  have b (n : ℤ) (hn : n ≤ 0) : agree z y n := by
    intro i
    rcases hn.eq_or_lt with e|e
    · subst n
      have u : Function.Injective digit := by
        intro p q
        cases p <;> cases q <;> simp [digit]
      exact (a 0 le_rfl i).symm.trans (u (congrFun h i))
    · simp [z,not_le.mpr e]
  have back (v : ι → Word) : f (state ((network σ).symm v)) = f (state v) := by
    simpa using (hf ((network σ).symm v)).symm
  exact (sameLimit f hc (network σ) hf x z (fun k n hn _ => forward σ a k n hn)).trans
    (sameLimit f hc (network σ).symm back z y (fun k n _ hn => backward σ b k n hn))

def flat (a : ι → Bit) : ι → Word := fun i _ => decide (a i = 1)

omit [Fintype ι] [DecidableEq ι] in
theorem sectionLaw (a : ι → Bit) : column (flat a) = a := by
  have e : ∀ b : Bit, digit (decide (b = 1)) = b := by decide
  funext i
  exact e _

theorem fullClassification (S : Set (Equiv.Perm ι)) (hs : S.Nonempty)
    (f : Population ι → α) (hc : ContinuousOn f (Set.range state)) :
    (∀ σ ∈ S, ∀ x, f (state (network σ x)) = f (state x)) ↔
    ∀ x y, totals S (column x) = totals S (column y) → f (state x) = f (state y) := by
  let g : (ι → Bit) → α := fun a => f (state (flat a))
  constructor
  · intro h
    obtain ⟨τ,hτ⟩ := hs
    have reduce (x : ι → Word) : g (column x) = f (state x) :=
      present τ f hc (h τ hτ) _ _ (sectionLaw _)
    have inv : stable S g := by
      intro σ hσ x
      rw [reduce,reduce,h σ hσ]
    intro x y e
    rw [← reduce x,← reduce y]
    exact (allReadouts S g).mp inv _ _ e
  · intro h σ hσ x
    apply h
    have inv : stable S (totals S) := (allReadouts S _).mpr (fun _ _ e => e)
    exact inv σ hσ x

end
end DeepThought.PhaseFullMemory
