import ClockOrigin
namespace DeepThought.LaunchDelay
open ClockOrigin SenderMemory
open scoped Classical
noncomputable section

variable {A Z B : Type} (G : Z → Z) (start : A → Z)
  (delay : A → ℕ)

def launch (a : A) := G^[delay a] (start a)

theorem recover (rev : Function.Injective G) (inj : Function.Injective start)
    (a b : A) (same : launch G start delay a = launch G start delay b)
    (time : delay a = delay b) : a = b := by
  unfold launch at same
  rw [time] at same
  exact inj ((rev.iterate _) same)

theorem separate_times (rev : Function.Injective G) (inj : Function.Injective start)
    (one : ∀ a b, launch G start delay a = launch G start delay b) :
    Function.Injective delay :=
  fun a b e => recover G start delay rev inj a b (one a b) e

variable [Fintype A]

theorem delay_budget (rev : Function.Injective G) (inj : Function.Injective start)
    (D : ℕ) (limit : ∀ a, delay a ≤ D) (one : ∀ a b,
      launch G start delay a = launch G start delay b) :
    Fintype.card A ≤ D+1 := by
  let enc (a : A) : Fin (D+1) := ⟨delay a,Nat.lt_succ_of_le (limit a)⟩
  have u : Function.Injective enc := fun _ _ e =>
    separate_times G start delay rev inj one (congrArg Fin.val e)
  simpa using Fintype.card_le_of_injective enc u

variable [Fintype Z]

abbrev Origins := Set.range (launch G start delay)

omit [Fintype Z] in
theorem capacity (rev : Function.Injective G) (inj : Function.Injective start)
    (D : ℕ) (limit : ∀ a, delay a ≤ D) :
    Fintype.card A ≤ Fintype.card (Origins G start delay) * (D+1) := by
  let enc (a : A) : Origins G start delay × Fin (D+1) :=
    (⟨launch G start delay a,a,rfl⟩,⟨delay a,Nat.lt_succ_of_le (limit a)⟩)
  have u : Function.Injective enc := by
    intro a b e
    exact recover G start delay rev inj a b
      (congrArg (fun p : Origins G start delay × Fin (D+1) => p.1.val) e)
      (congrArg (fun p : Origins G start delay × Fin (D+1) => p.2.val) e)
  simpa using Fintype.card_le_of_injective enc u

variable (output : Z → B) (word : ℕ → B)

theorem replay_cost (rev : Function.Injective G) (N m : ℕ)
    (ok : ∀ a t, t < N → output (G^[t] (launch G start delay a)) = word t)
    (sep : ∀ d, 0 < d → d < m → ∃ t, d+t < N ∧ word t ≠ word (d+t)) :
    m * Fintype.card (Origins G start delay) ≤ Fintype.card Z := by
  apply full_phase_rev G (fun z : Origins G start delay => z.val)
    output word N m _ rev Subtype.val_injective sep
  rintro ⟨z,a,rfl⟩ t h
  exact ok a t h

theorem remember_cost (rev : Function.Injective G) (N m : ℕ)
    (ok : ∀ a t, t < N → output (G^[t] (launch G start delay a)) = word t)
    (sep : ∀ d, 0 < d → d < m → ∃ t, d+t < N ∧ word t ≠ word (d+t))
    (decode : Z → A) (retain : ∀ a, decode (launch G start delay a) = a) :
    m * Fintype.card A ≤ Fintype.card Z :=
  full_phase_rev G (launch G start delay) output word N m ok rev
    (Function.LeftInverse.injective (show Function.LeftInverse decode
      (launch G start delay) from retain)) sep

variable (emit : Z → Bool)
theorem pulse_cost (rev : Function.Injective G)
    (ok : ∀ a, sends G emit (launch G start delay a) 512) :
    511 * Fintype.card (Origins G start delay) ≤ Fintype.card Z := by
  apply reversible_bound G emit (fun z : Origins G start delay => z.val)
    8 (by decide) _ rev Subtype.val_injective
  rintro ⟨z,a,rfl⟩
  exact ok a

def minimum (D : ℕ) := if D = 0 then 511 else if D ≤ 2 then 256 else 128

theorem table (rev : Function.Injective G) (inj : Function.Injective start)
    (ok : ∀ a, sends G emit (launch G start delay a) 512)
    (M D : ℕ) (size : Fintype.card Z = 4*M) (four : Fintype.card A = 4)
    (limit : ∀ a, delay a ≤ D) : minimum D ≤ M := by
  have p := pulse_cost G start delay emit rev ok
  rw [size] at p
  have c := capacity G start delay rev inj D limit
  rw [four] at c
  have pos : 0 < Fintype.card (Origins G start delay) := by
    by_contra! h
    rw [show Fintype.card (Origins G start delay) = 0 by omega, zero_mul] at c
    omega
  by_cases b : D ≤ 2
  · interval_cases D <;> norm_num [minimum] <;> omega
  · simp [minimum,b,show D ≠ 0 by omega]
    omega

theorem retention (rev : Function.Injective G)
    (ok : ∀ a, sends G emit (launch G start delay a) 512)
    (M : ℕ) (size : Fintype.card Z = 4*M) (four : Fintype.card A = 4)
    (decode : Z → A) (retain : ∀ a, decode (launch G start delay a) = a) :
    511 ≤ M := by
  have h : Function.Injective (launch G start delay) :=
    Function.LeftInverse.injective (show Function.LeftInverse decode
      (launch G start delay) from retain)
  have p := reversible_bound G emit (launch G start delay) 8 (by decide) ok rev h
  rw [size,four] at p
  norm_num at p
  omega

theorem timing_forced (rev : Function.Injective G) (inj : Function.Injective start)
    (ok : ∀ a, sends G emit (launch G start delay a) 512)
    (small : Fintype.card Z < 1022) : Function.Injective delay := by
  have p := pulse_cost G start delay emit rev ok
  have u : Subsingleton (Origins G start delay) :=
    Fintype.card_le_one_iff_subsingleton.mp (by omega)
  apply separate_times G start delay rev inj
  intro a b
  let p : Origins G start delay := ⟨launch G start delay a,a,rfl⟩
  let q : Origins G start delay := ⟨launch G start delay b,b,rfl⟩
  exact congrArg (fun z : Origins G start delay => z.val) (u.elim p q)

end
end DeepThought.LaunchDelay
