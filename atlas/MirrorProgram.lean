import PortTour
namespace DeepThought.MirrorProgram
open DeepThought.PortTour
open scoped Classical
noncomputable section

universe u
variable {A : Type u} {X : Type*} {N : ℕ} {F : X → X} {init : A → X} {out : X → Option A}
  {P : Equiv.Perm A} {R : X → X}

structure Mirror (F R : X → X) (out : X → Option A) : Prop where
  inv : Function.Involutive R
  reverse : ∀ x, F (R (F x)) = R x
  same : ∀ x, out (R x) = out x

theorem rewind (m : Mirror F R out) (n : ℕ) (x : X) : F^[n] (R (F^[n] x)) = R x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply' F n (R _), Function.iterate_succ_apply F n x,
      ih, m.reverse]

theorem block (run : ∀ a, F^[N+1] (init a) = init (P a)) (i : ℕ) (a : A) :
    F^[N+1] (F^[i] (init a)) = F^[i] (init (P a)) := by
  rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, run]

theorem visible_collision (s : Store F init out N) (m : Mirror F R out)
    (run : ∀ a, F^[N+1] (init a) = init (P a)) (a b : A)
    (i j : ℕ) (hi : 0 < i) (ui : i ≤ N) (hj : 0 < j) (uj : j ≤ N)
    (eq : R (F^[i] (init a)) = F^[j] (init b)) : P (P a) = a := by
  have e := congrArg out eq
  rw [m.same, s.holds a i hi ui, s.holds b j hj uj, Option.some.injEq] at e
  subst b
  have h := rewind m (N+1) (F^[i] (init (P.symm a)))
  rw [block run, P.apply_symm_apply, eq, block run] at h
  have v := congrArg out h
  rw [m.same, s.holds _ j hj uj, s.holds _ i hi ui, Option.some.injEq] at v
  rw [v, P.apply_symm_apply]

theorem collision (s : Store F init out N) (m : Mirror F R out)
    (run : ∀ a, F^[N+1] (init a) = init (P a)) (hn : 0 < N)
    (a b : A) (i j : Fin (N+1))
    (eq : R (slot F init (a,i)) = slot F init (b,j)) : P (P a) = a := by
  change R (F^[i.val] (init a)) = F^[j.val] (init b) at eq
  have e := congrArg out eq
  rw [m.same] at e
  by_cases u : i.val = 0
  · rw [u, Function.iterate_zero_apply, s.blank] at e
    have v : j.val = 0 := by
      by_contra h
      rw [s.holds b _ (by omega) (by omega)] at e
      contradiction
    rw [u, v, Function.iterate_zero_apply, Function.iterate_zero_apply] at eq
    apply visible_collision s m run a (P.symm b) 1 N (by decide) hn hn le_rfl
    apply s.rev
    rw [Function.iterate_one, m.reverse, eq, ← Function.iterate_succ_apply' F N, run,
      P.apply_symm_apply]
  · have v : 0 < j.val := by
      by_contra h
      rw [show j.val = 0 by omega, Function.iterate_zero_apply, s.blank,
        s.holds a _ (by omega) (by omega)] at e
      contradiction
    exact visible_collision s m run a b _ _ (by omega) (by omega) v (by omega) eq

abbrev Active (P : Equiv.Perm A) := {a : A // P (P a) ≠ a}

theorem price [Fintype A] [Fintype X] (s : Store F init out N) (m : Mirror F R out)
    (run : ∀ a, F^[N+1] (init a) = init (P a)) (hn : 0 < N) :
    (Fintype.card A + Fintype.card (Active P)) * (N+1) ≤ Fintype.card X := by
  let back := fun p : Active P × Fin (N+1) => R (slot F init (p.1.val,p.2))
  have inj : Function.Injective (Sum.elim (slot (N := N) F init) back) := by
    rintro (⟨a,i⟩|⟨a,i⟩) (⟨b,j⟩|⟨b,j⟩) h
    · exact congrArg Sum.inl (disjoint s h)
    · exact (b.property (collision s m run hn b a j i h.symm)).elim
    · exact (a.property (collision s m run hn a b i j h)).elim
    · have e : (a.val,i) = (b.val,j) := disjoint s (m.inv.injective h)
      exact congrArg Sum.inr (Prod.ext (Subtype.ext (congrArg Prod.fst e)) (Prod.mk.inj e).2)
  simpa [add_mul] using Fintype.card_le_of_injective _ inj

abbrev Labels (P : Equiv.Perm A) := A ⊕ Active P

def label (P : Equiv.Perm A) : Labels P → A := Sum.elim id Subtype.val

def flip (P : Equiv.Perm A) : Labels P → Labels P
  | .inl a => if h : P (P a) ≠ a then .inr ⟨a,h⟩ else .inl a
  | .inr a => .inl a.val

theorem twice (P : Equiv.Perm A) : Function.Involutive (flip P) := by
  rintro (a|a)
  · rw [flip]
    split
    · rfl
    · rename_i h
      simp [flip, h]
  · simp [flip, a.property]

theorem unchanged (P : Equiv.Perm A) (x : Labels P) : label P (flip P x) = label P x := by
  cases x with
  | inl a => rw [flip]; split <;> rfl
  | inr a => rfl

def turn (P : Equiv.Perm A) : Labels P → Labels P
  | .inl a => .inl (P a)
  | .inr a => .inr ⟨P.symm a.val, by
      intro h
      apply a.property
      have u := congrArg P h
      simpa using u⟩

theorem conjugate (P : Equiv.Perm A) (x : Labels P) :
    turn P (flip P (turn P x)) = flip P x := by
  cases x with
  | inl a =>
    by_cases h : P (P a) ≠ a
    · have u : P (P (P a)) ≠ P a := fun e => h (P.injective e)
      simp [turn, flip, h, u]
    · have e := not_not.mp h
      simp [turn, flip, e]
  | inr a => simp [turn, flip]

def extended (P : Equiv.Perm A) : Equiv.Perm (Labels P) where
  toFun := turn P
  invFun x := flip P (turn P (flip P x))
  left_inv x := by dsimp; rw [conjugate, twice P x]
  right_inv x := by dsimp; rw [conjugate, twice P x]

/-- Reverse the visible phases within each block. A blank separates two blocks. -/
def reflect (P : Equiv.Perm A) (x : Labels P × Fin (N+1)) : Labels P × Fin (N+1) :=
  if h : x.2.val = 0 then (turn P (flip P x.1), 0)
  else (flip P x.1, ⟨N+1-x.2.val, by omega⟩)

def read (P : Equiv.Perm A) (x : Labels P × Fin (N+1)) :=
  (pointer x).map (label P)

theorem reflection (P : Equiv.Perm A) (hn : 0 < N) :
    Mirror (advance (N := N) (extended P)) (reflect P) (read P) := by
  constructor
  · rintro ⟨a,i⟩
    by_cases h : i.val = 0
    · have e : i = 0 := Fin.ext h
      subst i
      simp [reflect, conjugate, twice P a]
    · have e : N+1-i.val ≠ 0 := by omega
      simp [reflect, h, e, twice P a, Fin.ext_iff]
      omega
  · rintro ⟨a,i⟩
    by_cases h : i.val = 0
    · have e : i = 0 := Fin.ext h
      subst i
      simp [advance, reflect, hn, extended]
    by_cases u : i.val < N
    · have v : N+1-(i.val+1) < N := by omega
      have e : advance (extended P) (a,i) = (a,⟨i.val+1,by omega⟩) := by simp [advance,u]
      rw [e]
      have r : reflect P (a, (⟨i.val+1,by omega⟩ : Fin (N+1))) =
          (flip P a, ⟨N+1-(i.val+1),by omega⟩) := by simp [reflect]
      rw [r]
      simp only [advance, dite_eq_left v, reflect, dite_eq_right h, Prod.mk.injEq, Fin.ext_iff, true_and]
      omega
    · have e : i.val = N := by omega
      simp [advance, reflect, e, hn.ne', extended, conjugate, hn]
  · rintro ⟨a,i⟩
    by_cases h : i.val = 0
    · simp [read, pointer, reflect, h]
    · have e : N+1-i.val ≠ 0 := by omega
      simp [read, pointer, reflect, h, e, unchanged]

def start (P : Equiv.Perm A) (N : ℕ) (a : A) : Labels P × Fin (N+1) := (.inl a,0)

theorem implements (P : Equiv.Perm A) (N : ℕ) :
    Store (advance (extended P)) (start P N) (read P) N := by
  refine ⟨reversible _, ?_, fun _ => rfl, ?_⟩
  · intro a b e
    exact Sum.inl.inj (congrArg Prod.fst e)
  intro a i hi h
  rw [start, stage _ _ _ h]
  simp [read, pointer, hi.ne', label]

theorem executes (P : Equiv.Perm A) (N : ℕ) (a : A) :
    (advance (extended P))^[N+1] (start P N a) = start P N (P a) := by
  exact wrap (extended P) N (.inl a)

theorem sharp [Fintype A] (P : Equiv.Perm A) (hn : 0 < N) :
    ∃ (Y : Type u) (fy : Fintype Y) (G T : Y → Y) (prep : A → Y) (display : Y → Option A),
      Store G prep display N ∧ Mirror G T display ∧
      (∀ a, G^[N+1] (prep a) = prep (P a)) ∧
      @Fintype.card Y fy = (Fintype.card A + Fintype.card (Active P))*(N+1) := by
  refine ⟨Labels P × Fin (N+1), inferInstance, advance (extended P), reflect P,
    start P N, read P, implements P N, reflection P hn, executes P N, ?_⟩
  simp only [Labels, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]

/-- An observer sees N+1 samples including the initial one. -/
def trace (F : X → X) (out : X → Option A) (n : ℕ) (x : X) (i : Fin (n+1)) :=
  out (F^[i.val] x)

theorem reverse_start (m : Mirror F R out) (n : ℕ) :
    Function.Involutive (fun x => R (F^[n] x)) := by
  intro x
  change R (F^[n] (R (F^[n] x))) = x
  rw [rewind m, m.inv x]

theorem reverse_trace (m : Mirror F R out) (n : ℕ) (x : X) :
    trace F out n (R (F^[n] x)) = fun i => trace F out n x i.rev := by
  funext i
  have e : F^[n] x = F^[i.val] (F^[n-i.val] x) := by
    rw [← Function.iterate_add_apply, show i.val+(n-i.val) = n by omega]
  change out (F^[i.val] (R (F^[n] x))) = out (F^[i.rev.val] x)
  have r : i.rev.val = n-i.val := by simp [Fin.rev]
  rw [r]
  conv_lhs => rw [e, rewind m, m.same]

/-- Any score, including a classifier on the whole record, has the same weighted
sum on forward and reversed records for a stationary mirror-invariant ensemble. -/
theorem no_direction [Fintype X] (m : Mirror F R out) (n : ℕ)
    (μ : X → ℝ) (stat : ∀ x, μ (F x) = μ x) (even : ∀ x, μ (R x) = μ x)
    (test : (Fin (n+1) → Option A) → ℝ) :
    (∑ x, μ x * test (trace F out n x)) =
      ∑ x, μ x * test (fun i => trace F out n x i.rev) := by
  have w (j : ℕ) (x : X) : μ (F^[j] x) = μ x := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', stat, ih]
  let E := Equiv.ofBijective _ (reverse_start m n).bijective
  rw [← Equiv.sum_comp E (fun x => μ x * test (trace F out n x))]
  refine Finset.sum_congr rfl fun x _ => ?_
  change μ (R (F^[n] x)) * test (trace F out n (R (F^[n] x))) = _
  rw [even, w, reverse_trace m]

theorem directed_pair (s : Store F init out N) (run : ∀ a, F^[N+1] (init a) = init (P a))
    (hn : 0 < N) (a : A) (long : P (P a) ≠ a) :
    out (F (init a)) = some a ∧ out (F (F^[N+1] (init a))) = some (P a) ∧
      ¬ ∃ b, out (F (init b)) = some (P a) ∧ out (F (F^[N+1] (init b))) = some a := by
  have one (b : A) : out (F (init b)) = some b := s.holds b 1 (by decide) hn
  refine ⟨one a, by rw [run, one], ?_⟩
  rintro ⟨b,h,e⟩
  rw [one, Option.some.injEq] at h
  rw [run, one, Option.some.injEq, h] at e
  exact long e

/-- In a stationary ensemble the full forward-vs-backward difference is a
reweighting of the starting states. -/
theorem source [Fintype X] (m : Mirror F R out) (n : ℕ)
    (μ : X → ℝ) (stat : ∀ x, μ (F x) = μ x)
    (test : (Fin (n+1) → Option A) → ℝ) :
    (∑ x, μ x * test (trace F out n x)) -
      (∑ x, μ x * test (fun i => trace F out n x i.rev)) =
      ∑ x, (μ x - μ (R x)) * test (trace F out n x) := by
  have w (j : ℕ) (x : X) : μ (R (F^[j] x)) = μ (R x) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', ← stat (R (F _)), m.reverse, ih]
  let E := Equiv.ofBijective _ (reverse_start m n).bijective
  simp only [sub_mul, Finset.sum_sub_distrib]
  congr 1
  rw [← Equiv.sum_comp E (fun x => μ (R x) * test (trace F out n x))]
  refine Finset.sum_congr rfl fun x _ => ?_
  change _ = μ (R (R (F^[n] x))) * test (trace F out n (R (F^[n] x)))
  have a : μ (R (R (F^[n] x))) = μ x := by rw [← w n (R (F^[n] x)), rewind m, m.inv x]
  rw [a, reverse_trace m]

end
end DeepThought.MirrorProgram
