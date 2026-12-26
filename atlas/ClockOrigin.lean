import PhasePort
namespace DeepThought.ClockOrigin
open DyadicReplay SenderMemory
variable {Z A : Type} (G : Z → Z) (emit : Z → Bool) (init : A → Z)

-- A collision between two possible starts forces identical suffixes.
theorem suffix {N i j : ℕ} (ok : ∀ a, sends G emit (init a) N)
    (a b : A) (e : G^[i] (init a) = G^[j] (init b))
    (t : ℕ) (l : i+t < N) (r : j+t < N) :
    pulseAt (i+t) = pulseAt (j+t) := by
  rw [← ok a _ l,← ok b _ r,add_comm i t,add_comm j t,
    Function.iterate_add_apply,Function.iterate_add_apply,e]

theorem incompatible (k : ℕ) (hp : 16 ≤ 2^k) (i j : ℕ)
    (l : i < j) (early : i ≤ 2^k) (late : j ≤ 2^k+4) :
    ∃ t, j+t < 2^k*2 ∧ pulseAt (i+t) ≠ pulseAt (j+t) := by
  by_cases short : j-i < 2^k
  · refine ⟨2^k-i,by omega,?_⟩
    rw [Nat.add_sub_of_le early,at_power,gap k _ (by omega) (by omega)]
    decide
  · refine ⟨8-i,by omega,?_⟩
    rw [Nat.add_sub_of_le (by omega : i ≤ 8),gap k (j+(8-i)) (by omega) (by omega)]
    exact fun h => Bool.noConfusion ((at_power 3).symm.trans h)

theorem distinct (k : ℕ) (hp : 16 ≤ 2^k)
    (ok : ∀ a, sends G emit (init a) (2^k*2)) (a b : A)
    (i j : ℕ) (l : i < j) (early : i ≤ 2^k) (late : j ≤ 2^k+4) :
    G^[i] (init a) ≠ G^[j] (init b) := by
  intro e
  obtain ⟨t,h,ne⟩ := incompatible k hp i j l early late
  exact ne (suffix G emit init ok a b e t (by omega) h)

theorem reversible_distinct (k : ℕ) (hp : 16 ≤ 2^k)
    (ok : ∀ a, sends G emit (init a) (2^k*2)) (rev : Function.Injective G)
    (a b : A) (i j : ℕ) (l : i < j) (late : j < 2^k*2-1) :
    G^[i] (init a) ≠ G^[j] (init b) := by
  intro e
  have eq : G^[0] (init a) = G^[j-i] (init b) := by
    apply rev.iterate i
    rw [Function.iterate_zero_apply,← Function.iterate_add_apply,Nat.add_sub_of_le l.le]
    exact e
  by_cases small : j-i ≤ 2^k+4
  · exact distinct G emit init k hp ok a b 0 (j-i) (by omega) (by omega) small eq
  · have m := suffix G emit init ok a b eq 1 (by omega) (by omega)
    rw [gap k (j-i+1) (by omega) (by omega)] at m
    exact Bool.noConfusion ((at_power 0).symm.trans m)

variable [Fintype Z] [Fintype A]

theorem reversible_bound (k : ℕ) (hp : 16 ≤ 2^k)
    (ok : ∀ a, sends G emit (init a) (2^k*2)) (rev : Function.Injective G)
    (inj : Function.Injective init) :
    (2^k*2-1) * Fintype.card A ≤ Fintype.card Z := by
  let enc (p : Fin (2^k*2-1) × A) := G^[p.1.val] (init p.2)
  have unique : Function.Injective enc := by
    rintro ⟨i,a⟩ ⟨j,b⟩ e
    change G^[i.val] (init a) = G^[j.val] (init b) at e
    rcases lt_trichotomy i.val j.val with l|m|g
    · exact (reversible_distinct G emit init k hp ok rev a b _ _ l j.isLt e).elim
    · obtain rfl := Fin.ext m
      exact Prod.ext rfl (inj ((rev.iterate _) e))
    · exact (reversible_distinct G emit init k hp ok rev b a _ _ g i.isLt e.symm).elim
  simpa using Fintype.card_le_of_injective enc unique

theorem ordinary_bound (k : ℕ) (hp : 16 ≤ 2^k)
    (ok : ∀ a, sends G emit (init a) (2^k*2))
    (sync : ∀ t : ℕ, Function.Injective fun a => G^[t] (init a))
    (a₀ : A) (cycle : Function.Injective fun i : Fin 4 =>
      G^[2^k+1+i.val] (init a₀)) :
    (2^k+1) * Fintype.card A + 4 ≤ Fintype.card Z := by
  let pre (p : Fin (2^k+1) × A) := G^[p.1.val] (init p.2)
  let post (i : Fin 4) := G^[2^k+1+i.val] (init a₀)
  have disj (p : Fin (2^k+1) × A) (i : Fin 4) : pre p ≠ post i :=
    distinct G emit init k hp ok p.2 a₀ p.1.val (2^k+1+i.val)
      (by omega) (by omega) (by omega)
  have unique : Function.Injective (Sum.elim pre post) := by
    rintro (⟨i,a⟩|s) (⟨j,b⟩|t) e
    · change G^[i.val] (init a) = G^[j.val] (init b) at e
      rcases lt_trichotomy i.val j.val with l|m|g
      · exact (distinct G emit init k hp ok a b _ _ l (by omega) (by omega) e).elim
      · obtain rfl := Fin.ext m
        have eq : a = b := sync i.val e
        rw [eq]
      · exact (distinct G emit init k hp ok b a _ _ g (by omega) (by omega) e.symm).elim
    · exact (disj (i,a) t e).elim
    · exact (disj (j,b) s e.symm).elim
    · exact congrArg Sum.inr (cycle e)
  simpa using Fintype.card_le_of_injective _ unique

theorem example_ordinary (M : ℕ) (size : Fintype.card Z = M*4)
    (k : ℕ) (hp : 16 ≤ 2^k) (h : 2^k = 256)
    (ok : ∀ a, sends G emit (init a) (2^k*2))
    (sync : ∀ t : ℕ, Function.Injective fun a => G^[t] (init a))
    (a₀ : A) (cycle : Function.Injective fun i : Fin 4 =>
      G^[2^k+1+i.val] (init a₀)) : 64 * Fintype.card A + 2 ≤ M := by
  have p := ordinary_bound G emit init k hp ok sync a₀ cycle
  rw [size,h] at p
  have pos := Fintype.card_pos_iff.mpr (show Nonempty A from ⟨a₀⟩)
  omega

theorem example_reversible (M : ℕ) (size : Fintype.card Z = M*4)
    (ok : ∀ a, sends G emit (init a) 512) (rev : Function.Injective G)
    (inj : Function.Injective init) (few : Fintype.card A < 4) :
    128 * Fintype.card A ≤ M := by
  have p := reversible_bound G emit init 8 (by decide) ok rev inj
  rw [size] at p
  norm_num at p
  omega

-- With all origins allowed, compare possible starts at every elapsed time.
variable {B : Type} (readout : Z → B) (word : ℕ → B)

theorem full_phase (N m : ℕ)
    (ok : ∀ a t, t < N → readout (G^[t] (init a)) = word t)
    (sync : ∀ t : ℕ, Function.Injective fun a => G^[t] (init a))
    (sep : ∀ i j, i < j → j < m → ∃ t, j+t < N ∧ word (i+t) ≠ word (j+t)) :
    m * Fintype.card A ≤ Fintype.card Z := by
  let enc (p : Fin m × A) := G^[p.1.val] (init p.2)
  have diff (i j : Fin m) (a b : A) (l : i.val < j.val)
      (e : G^[i.val] (init a) = G^[j.val] (init b)) : False := by
    obtain ⟨t,h,ne⟩ := sep _ _ l j.isLt
    apply ne
    rw [← ok a _ (by omega),← ok b _ h,add_comm i.val t,add_comm j.val t,
      Function.iterate_add_apply,Function.iterate_add_apply,e]
  have inj : Function.Injective enc := by
    rintro ⟨i,a⟩ ⟨j,b⟩ e
    rcases lt_trichotomy i.val j.val with l|m'|g
    · exact (diff i j a b l e).elim
    · obtain rfl := Fin.ext m'
      exact Prod.ext rfl (sync i.val e)
    · exact (diff j i b a g e.symm).elim
  simpa using Fintype.card_le_of_injective _ inj

theorem full_phase_rev (N m : ℕ)
    (ok : ∀ a t, t < N → readout (G^[t] (init a)) = word t)
    (rev : Function.Injective G) (inj : Function.Injective init)
    (sep : ∀ d, 0 < d → d < m → ∃ t, d+t < N ∧ word t ≠ word (d+t)) :
    m * Fintype.card A ≤ Fintype.card Z := by
  let enc (p : Fin m × A) := G^[p.1.val] (init p.2)
  have diff (i j : Fin m) (a b : A) (l : i.val < j.val)
      (e : G^[i.val] (init a) = G^[j.val] (init b)) : False := by
    have eq : init a = G^[j.val-i.val] (init b) := by
      apply rev.iterate i.val
      rw [← Function.iterate_add_apply,Nat.add_sub_of_le l.le]
      exact e
    obtain ⟨t,h,ne⟩ := sep (j.val-i.val) (by omega) (by omega)
    apply ne
    rw [← ok a _ (by omega),← ok b _ h,add_comm (j.val-i.val) t,
      Function.iterate_add_apply,eq]
  have unique : Function.Injective enc := by
    rintro ⟨i,a⟩ ⟨j,b⟩ e
    rcases lt_trichotomy i.val j.val with l|m'|g
    · exact (diff i j a b l e).elim
    · obtain rfl := Fin.ext m'
      exact Prod.ext rfl (inj ((rev.iterate i.val) e))
    · exact (diff j i b a g e.symm).elim
  simpa using Fintype.card_le_of_injective _ unique

end DeepThought.ClockOrigin
