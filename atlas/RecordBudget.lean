import RecordEvents
namespace DeepThought.RecordBudget
open DeepThought.RecordEvents DeepThought.CollectiveRecord DeepThought.RecordDivergence Real
noncomputable section
variable {V : Type} [DecidableEq V] {n : ℕ} [NeZero n]
variable (f : (V → ZMod n) → ZMod n) (i : V) (q : ZMod n → ℝ)

theorem shift (h : Step f i 1 ∨ Step f i (-1)) (k : ZMod n) :
    ∃ a, ∀ x, f (write i a x) = f x + k := by
  rcases h with h|h
  · refine ⟨k,fun x => ?_⟩
    change f (x + pulse i k) = _
    simpa [nsmul_eq_mul] using push f i 1 h x k.val
  refine ⟨-k,fun x => ?_⟩
  change f (x + pulse i (-k)) = _
  simpa [nsmul_eq_mul] using push f i (-1) h x (-k).val

variable [Fintype V]
def law (x : V → ZMod n) := (q (f x) * (n : ℝ)) * flat x

theorem output (p : (V → ZMod n) × ZMod n) :
    flat (exchange f i p).1 * q (exchange f i p).2 = law f q p.1 * (1 / (n : ℝ)) := by
  change flat p.1 * q (f p.1) = _
  unfold law
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  field_simp

theorem average (h : Step f i 1 ∨ Step f i (-1)) (A : (V → ZMod n) → ℝ)
    (skip : ∀ x y, (∀ j, j ≠ i → x j = y j) → A x = A y) :
    ∑ x, law f q x * A x = (∑ k, q k) * ∑ x, flat x * A x := by
  have trans (k : ZMod n) :
      ∑ x, q (f x + k) * (flat x * A x) = ∑ x, q (f x) * (flat x * A x) := by
    obtain ⟨a,ha⟩ := shift f i h k
    rw [← Equiv.sum_comp (write i a) (fun x => q (f x) * (flat x * A x))]
    apply Finset.sum_congr rfl
    intro x _
    rw [ha,skip (write i a x) x]
    · rfl
    intro j hj
    change x j + pulse i a j = x j
    simp [pulse,hj]
  calc
    _ = ∑ k : ZMod n, ∑ x, q (f x + k) * (flat x * A x) := by
      simp_rw [trans]
      rw [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      unfold law
      ring
    _ = _ := by
      rw [Finset.sum_comm,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.sum_mul]
      exact congrArg (· * (flat x * A x)) (Equiv.sum_comp (Equiv.addLeft (f x)) q)

theorem hidden (l : List (V × V)) (conn : DeepThought.RecordMix.Connected l)
    (S : V → Prop) (hi : S i) (ok : Counts l S f) (hq : ∑ k, q k = 1)
    (j : V) (A : (V → ZMod n) → ℝ)
    (skip : ∀ x y, (∀ k, k ≠ j → x k = y k) → A x = A y) :
    ∑ x, law f q x * A x = ∑ x, flat x * A x := by
  rw [average f j q (signs l conn S i hi f ok j) A skip,hq,one_mul]

theorem mass (h : Step f i 1 ∨ Step f i (-1)) :
    ∑ x, law f q x = ∑ k, q k := by
  simpa [flat] using average f i q h (fun _ => 1) (by intros; rfl)

theorem budget (h : Step f i 1) :
    KL (law f q) flat = KL q (fun _ => 1 / (n : ℝ)) := by
  unfold KL
  rw [← mass f i (fun k => term (q k) (1 / (n : ℝ))) (.inl h)]
  apply Finset.sum_congr rfl
  intro x _
  have p : flat x ≠ 0 := by unfold flat; positivity
  unfold law term
  simp only [mul_div_cancel_right₀ _ p,one_div,div_inv_eq_mul]
  ring

theorem entropy (h : Step f i 1) (hq : ∑ k, q k = 1) :
    KL (law f q) flat = log (n : ℝ) + ∑ k, q k * log (q k) := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  rw [budget f i q h]
  have eq (k : ZMod n) : term (q k) (1 / (n : ℝ)) =
      q k * log (n : ℝ) + q k * log (q k) := by
    by_cases z : q k = 0
    · simp [term,z]
    rw [term,one_div,div_inv_eq_mul,Real.log_mul z hn]
    ring
  unfold KL
  simp_rw [eq]
  rw [Finset.sum_add_distrib,← Finset.sum_mul,hq,one_mul]

theorem transfer (h : Step f i 1) (hq : ∑ k, q k = 1) (pos : ∀ k, 0 ≤ q k) (τ : ℝ) :
    free (law f q) (fun _ => 0) τ - free (flat : (V → ZMod n) → ℝ) (fun _ => 0) τ =
    free q (fun _ => 0) τ - free (fun _ : ZMod n => 1 / (n : ℝ)) (fun _ => 0) τ := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  rw [gibbs (law f q) flat (fun _ => 0) τ (τ * log (flat (0 : V → ZMod n)))
    (by intro x; unfold law flat; have := pos (f x); positivity)
    (by intro x; unfold flat; positivity) ((mass f i q (.inl h)).trans hq)
    (by simp [flat]) (by intro x; rw [zero_add]; rfl),budget f i q h]
  symm
  exact gibbs q (fun _ => 1 / (n : ℝ)) (fun _ => 0) τ (τ * log (1 / (n : ℝ)))
    pos (by intro; positivity) hq (by simp [ZMod.card,hn.ne']) (by intro; rw [zero_add])

end
end DeepThought.RecordBudget
