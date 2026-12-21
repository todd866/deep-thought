import MirrorProgram
namespace DeepThought.TickMirror
open DeepThought.MirrorProgram
noncomputable section

variable {X A : Type*} {F R : X → X} {out : X → Option A} {E : X → Prop}

/-- Events are mirror invariant. Only event states need a finite next event. -/
structure Clock (F R : X → X) (E : X → Prop) where
  stable : ∀ x, E x → E (R x)
  gap : Subtype E → ℕ
  pos : ∀ x, 0 < gap x
  hit : ∀ x, E (F^[gap x] x.val)
  silent : ∀ x i, 0 < i → i < gap x → ¬ E (F^[i] x.val)

variable (c : Clock F R E) (m : Mirror F R out)

def tick (x : Subtype E) : Subtype E := ⟨_, c.hit x⟩
def reflect (x : Subtype E) : Subtype E := ⟨_, c.stable x x.property⟩

include m

theorem back (x : Subtype E) (i : ℕ) (hi : i ≤ c.gap x) :
    F^[i] (reflect c (tick c x)).val = R (F^[c.gap x - i] x.val) := by
  change F^[i] (R (F^[c.gap x] x.val)) = _
  have e : F^[c.gap x] x.val = F^[i] (F^[c.gap x - i] x.val) := by
    rw [← Function.iterate_add_apply, Nat.add_sub_of_le hi]
  rw [e, rewind m]

theorem gap_reverse (x : Subtype E) : c.gap (reflect c (tick c x)) = c.gap x := by
  apply le_antisymm
  · by_contra! h
    apply c.silent _ _ (c.pos x) h
    rw [back c m x _ le_rfl, Nat.sub_self, Function.iterate_zero_apply]
    exact c.stable _ x.property
  · by_contra! h
    have a := c.hit (reflect c (tick c x))
    rw [back c m x _ h.le] at a
    have b := c.stable _ a
    rw [m.inv] at b
    exact c.silent x _ (by omega) (Nat.sub_lt (c.pos x) (c.pos _)) b

theorem induced : Mirror (tick c) (reflect c) (fun x => out x.val) where
  inv x := Subtype.ext (m.inv x.val)
  same x := m.same x.val
  reverse x := by
    apply Subtype.ext
    change F^[c.gap (reflect c (tick c x))] (reflect c (tick c x)).val = R x.val
    rw [gap_reverse c m, back c m x _ le_rfl, Nat.sub_self, Function.iterate_zero_apply]

/-- A total deterministic update on registered labels can only swap or
hold labels if every reflected event is subject to the same rule. -/
theorem program (P : Option A → Option A)
    (run : ∀ x : Subtype E, out (tick c x).val = P (out x.val)) (x : Subtype E) :
    P (P (out x.val)) = out x.val := by
  have r := run (reflect c (tick c x))
  have same (y : Subtype E) : out (reflect c y).val = out y.val := m.same _
  rw [(induced c m).reverse, same, same, run] at r
  exact r.symm

variable {μ : X → ℝ} (stat : ∀ x, μ (F x) = μ x)
  (even : ∀ x, μ (R x) = μ x)

omit m in
theorem stationary (x : Subtype E) (h : ∀ y, μ (F y) = μ y) :
    μ (tick c x).val = μ x.val := by
  suffices ∀ i : ℕ, μ (F^[i] x.val) = μ x.val from this (c.gap x)
  intro i
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', h, ih]


/-- The phase i is i+1 steps before the event, including the previous
event and excluding the target. -/
abbrev Phase := (x : Subtype E) × Fin (c.gap (reflect c x))

def origin (p : Phase c) : X := R (F^[p.2.val + 1] (reflect c p.1).val)

theorem next (p : Phase c) : F^[p.2.val+1] (origin c p) = p.1.val := by
  unfold origin
  rw [rewind m]
  exact m.inv _

theorem none_before (p : Phase c) (j : ℕ) (hj : 0 < j) (lt : j < p.2.val+1) :
    ¬ E (F^[j] (origin c p)) := by
  have a : F^[j] (origin c p) =
      R (F^[p.2.val+1-j] (reflect c p.1).val) := by
    unfold origin
    have e : F^[p.2.val+1] (reflect c p.1).val =
        F^[j] (F^[p.2.val+1-j] (reflect c p.1).val) := by
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le lt.le]
    rw [e, rewind m]
  rw [a]
  intro h
  have b := c.stable _ h
  rw [m.inv] at b
  have := p.2.isLt
  exact c.silent (reflect c p.1) _ (by omega) (by omega) b

theorem unique_phase : Function.Injective (origin c) := by
  have aux (p q : Phase c) (h : origin c p = origin c q) : p.2.val ≤ q.2.val := by
    by_contra! lt
    apply none_before c m p (q.2.val+1) (by omega) (by omega)
    rw [h, next c m]
    exact q.1.property
  intro p q h
  have k := le_antisymm (aux p q h) (aux q p h.symm)
  have l : p.1 = q.1 := by
    apply Subtype.ext
    rw [← next c m p, ← next c m q, h, k]
  obtain ⟨x,i⟩ := p
  obtain ⟨y,j⟩ := q
  change x = y at l
  subst y
  exact congrArg (Sigma.mk x) (Fin.ext k)

theorem covered (y : X) : y ∈ Set.range (origin c) ↔ ∃ i : ℕ, E (F^[i+1] y) := by
  classical
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨p.2.val, by rw [next c m]; exact p.1.property⟩
  intro h
  let i := Nat.find h
  let x : Subtype E := ⟨F^[i+1] y, Nat.find_spec h⟩
  have rev (k : ℕ) (hk : k ≤ i+1) :
      F^[k] (reflect c x).val = R (F^[i+1-k] y) := by
    change F^[k] (R (F^[i+1] y)) = _
    have e : F^[i+1] y = F^[k] (F^[i+1-k] y) := by
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le hk]
    rw [e, rewind m]
  have lt : i < c.gap (reflect c x) := by
    by_contra! bad
    have a := c.hit (reflect c x)
    rw [rev _ (by omega)] at a
    have b := c.stable _ a
    rw [m.inv, show i+1-c.gap (reflect c x) = i-c.gap (reflect c x)+1 by omega] at b
    have d : i ≤ i-c.gap (reflect c x) := Nat.find_min' h b
    have := c.pos (reflect c x)
    omega
  refine ⟨⟨x,⟨i,lt⟩⟩, ?_⟩
  change R (F^[i+1] (reflect c x).val) = y
  rw [rev _ le_rfl, Nat.sub_self, Function.iterate_zero_apply, m.inv]

variable [Fintype (Subtype E)]
include stat


theorem phase_mass (f : Subtype E → ℝ) :
    (∑ p : Phase c, μ (origin c p) * f p.1) =
      ∑ x : Subtype E, μ x.val * (c.gap (reflect c x) : ℝ) * f x := by
  have a (i : ℕ) (x : X) : μ (F^[i] x) = μ x := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', stat, ih]
  have b (p : Phase c) : μ (origin c p) = μ p.1.val := by
    rw [← a (p.2.val+1) (origin c p), next c m]
  simp_rw [b]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [mul_comm, mul_assoc, mul_left_comm]



theorem corrected (f : Subtype E → ℝ) :
    (∑ p : Phase c, μ (origin c p) * (f p.1 / (c.gap (reflect c p.1) : ℝ))) =
      ∑ x : Subtype E, μ x.val * f x := by
  rw [phase_mass c m stat (fun x => f x / (c.gap (reflect c x) : ℝ))]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h : (0 : ℝ) < c.gap (reflect c x) := by exact_mod_cast c.pos _
  field_simp

include even

theorem event_law (n : ℕ) (f : (Fin (n+1) → Option A) → ℝ) :
    (∑ x : Subtype E, μ x.val * f (trace (tick c) (fun y => out y.val) n x)) =
    ∑ x : Subtype E, μ x.val * f (fun i => trace (tick c) (fun y => out y.val) n x i.rev) :=
  no_direction (induced c m) n (fun x => μ x.val) (fun x => stationary c x stat)
    (fun x => even x.val) f

/-- Waiting from a random phase biases the start by the incoming gap.
After reversal the same weight is the outgoing gap of the last event. -/
theorem wait_law (n : ℕ) (f : (Fin (n+1) → Option A) → ℝ) :
    (∑ x : Subtype E, μ x.val * (c.gap (reflect c x) : ℝ) *
      f (fun i => trace (tick c) (fun y => out y.val) n x i.rev)) =
    ∑ x : Subtype E, μ x.val * (c.gap ((tick c)^[n] x) : ℝ) *
      f (trace (tick c) (fun y => out y.val) n x) := by
  let e := Equiv.ofBijective _ (reverse_start (induced c m) n).bijective
  have w (j : ℕ) (x : Subtype E) : μ ((tick c)^[j] x).val = μ x.val := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', stationary c _ stat, ih]
  rw [← Equiv.sum_comp e (fun x => μ x.val * (c.gap ((tick c)^[n] x) : ℝ) *
      f (trace (tick c) (fun y => out y.val) n x))]
  refine Finset.sum_congr rfl fun x _ => ?_
  have he : e x = reflect c ((tick c)^[n] x) := rfl
  have em (y : Subtype E) : μ (reflect c y).val = μ y.val := even _
  rw [he, em, w, rewind (induced c m), reverse_trace (induced c m)]

end
end DeepThought.TickMirror
