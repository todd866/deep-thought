import ObserverCounter

noncomputable section
namespace DeepThought.ObserverOverlap

-- Two independent observers in different worlds. Hit n s is the chance
-- of matching final states after n more steps from a pair s.
variable {S : Type}

def path (step : S → S → Prop) (target : S → Prop) : ℕ → S → Prop
  | 0, s => target s
  | n+1, s => ∃ t, step s t ∧ path step target n t

theorem floorBound (step : S → S → Prop) (target : S → Prop)
    (hit : ℕ → S → ℝ) (q : ℝ) (hq : 0 ≤ q) (L : ℕ)
    (base : ∀ s, target s → 1 ≤ hit 0 s)
    (edge : ∀ n s t, step s t → q * hit n t ≤ hit (n+1) s)
    (average : ∀ n s r, (∀ t, step s t → r ≤ hit n t) → r ≤ hit (n+1) s)
    (sync : ∀ s, path step target L s) :
    ∀ n s, q^L ≤ hit (L+n) s := by
  have walk : ∀ k s, path step target k s → q^k ≤ hit k s := by
    intro k
    induction k with
    | zero => intro s h; rw [pow_zero]; exact base s h
    | succ k ih =>
      intro s h
      obtain ⟨t,e,p⟩ := h
      rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left (ih t p) hq).trans (edge k s t e)
  intro n
  induction n with
  | zero => exact fun s => walk L s (sync s)
  | succ n ih =>
    intro s
    exact average (L+n) s _ (fun t _ => ih t)

-- Two histories of equal length from a root in a closed strongly
-- connected class can return to the root in the same number of ticks.
theorem returnTogether (f : S → Bool → S) (root : S)
    (u v i j : List Bool) (eq : u.length = v.length)
    (hi : i.foldl f (u.foldl f root) = root)
    (hj : j.foldl f (v.foldl f root) = root) :
    ∃ a b : List Bool, a.length = b.length ∧
      a.foldl f (u.foldl f root) = root ∧ b.foldl f (v.foldl f root) = root := by
  refine ⟨i ++ v ++ j, j ++ u ++ i, ?_, ?_, ?_⟩
  · simp only [List.length_append]; omega
  · simp only [List.foldl_append, hi, hj]
  · simp only [List.foldl_append, hj, hi]

end DeepThought.ObserverOverlap
