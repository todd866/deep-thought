import Mathlib
namespace DeepThought.EventPhase
variable {X : Type} (F : Equiv.Perm X) (r : X → ℕ) {k : ℕ}
abbrev State := {p : X × ℕ // p.2 ≤ r p.1}
def start (x : X) : State r := ⟨(x,0), Nat.zero_le _⟩
def advance (p : State r) : State r :=
  if h : p.val.2 < r p.val.1 then ⟨(p.val.1,p.val.2+1),h⟩
  else start r (F p.val.1)
def retreat (p : State r) : State r :=
  if p.val.2 = 0 then ⟨(F.symm p.val.1, r (F.symm p.val.1)), le_rfl⟩
  else ⟨(p.val.1,p.val.2-1), le_trans (Nat.sub_le ..) p.property⟩
def motion : Equiv.Perm (State r) where
  toFun := advance F r
  invFun := retreat F r
  left_inv := by
    rintro ⟨⟨x,i⟩,hi⟩
    change i ≤ r x at hi
    by_cases l : i < r x
    · simp [advance, retreat, l]
    · have e : i = r x := by omega
      subst i
      simp [advance, retreat, start]
  right_inv := by
    rintro ⟨⟨x,i⟩,hi⟩
    change i ≤ r x at hi
    cases i with
    | zero => simp [advance, retreat, start]
    | succ j =>
      have l : j < r x := hi
      simp [advance, retreat, l]

def coupled (k : ℕ) : Equiv.Perm (State r × ZMod k) :=
  (motion F r).prodCongr (Equiv.addRight 1)

theorem running (x : X) (z : ZMod k) (i : ℕ) (h : i ≤ r x) :
    (coupled F r k)^[i] (start r x, z) =
      (⟨(x,i),h⟩, z + (i : ZMod k)) := by
  induction i with
  | zero => simp [start]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    have l : n < r x := h
    simp [coupled, motion, advance, l, add_assoc]

theorem next_event (x : X) (z : ZMod k) :
    (coupled F r k)^[r x + 1] (start r x, z) =
      (start r (F x), z + (r x : ZMod k) + 1) := by
  rw [Function.iterate_succ_apply', running F r x z _ le_rfl]
  simp [coupled, motion, advance]

theorem no_earlier (x : X) (z : ZMod k) (i : ℕ) (p : 0 < i) (l : i < r x + 1) :
    ((coupled F r k)^[i] (start r x,z)).1.val.2 ≠ 0 := by
  rw [running F r x z i (by omega)]
  exact p.ne'

def phases (z : ZMod k) (x : X) : ℕ → ZMod k
  | 0 => z
  | n+1 => phases z x n + (r (F^[n] x) : ZMod k) + 1

def steps (x : X) : ℕ → ℕ
  | 0 => 0
  | n+1 => (r (F^[n] x) + 1) + steps x n

theorem registration (x : X) (z : ZMod k) (n : ℕ) :
    (coupled F r k)^[steps F r x n] (start r x,z) =
      (start r (F^[n] x), phases F r z x n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [steps, Function.iterate_add_apply, ih, next_event, phases,
      Function.iterate_succ_apply']

theorem difference (x : X) (z : ZMod k) (n : ℕ) :
    phases F r z x (n+1) - phases F r z x n - 1 = (r (F^[n] x) : ZMod k) := by
  rw [phases]
  abel

theorem same_trace (x y : X) (z : ZMod k) :
    phases F r z x = phases F r z y ↔
    ∀ n : ℕ, (r (F^[n] x) : ZMod k) = (r (F^[n] y) : ZMod k) := by
  constructor
  · intro e n
    rw [← difference F r x z n, ← difference F r y z n, e]
  · intro e
    funext n
    induction n with
    | zero => rfl
    | succ n ih => rw [phases, phases, ih, e n]

-- One autonomous system for all symbol and hidden winding sequences.
abbrev Tape (k : ℕ) := ℤ → ZMod k × ℕ

def shift (k : ℕ) : Equiv.Perm (Tape k) where
  toFun w j := w (j+1)
  invFun w j := w (j-1)
  left_inv w := by funext j; simp
  right_inv w := by funext j; simp

variable [NeZero k]

def height (w : Tape k) : ℕ := (w 0).1.val + k * (w 0).2

omit [NeZero k] in
theorem position (w : Tape k) (n : ℕ) (j : ℤ) :
    ((shift k)^[n] w) j = w (j+n) := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    rw [ih]
    change w (j + n + 1) = _
    simp [add_assoc]

def trace (z : ZMod k) (w : Tape k) := phases (shift k) height z w

theorem decode (z : ZMod k) (w : Tape k) (n : ℕ) :
    trace z w (n+1) - trace z w n - 1 = (w n).1 := by
  unfold trace
  rw [difference]
  simp [height, position]

theorem trace_iff (z : ZMod k) (v w : Tape k) :
    trace z v = trace z w ↔ ∀ n : ℕ, (v n).1 = (w n).1 := by
  unfold trace
  rw [same_trace]
  simp [height, position]

def realise (p : ℕ → ZMod k) (u : ℕ → ℕ) : Tape k :=
  fun j => (p (j.toNat + 1) - p j.toNat - 1, u j.toNat)

theorem arbitrary_trace (p : ℕ → ZMod k) (u : ℕ → ℕ) :
    trace (p 0) (realise p u) = p := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := decode (p 0) (realise p u) n
    rw [ih] at h
    simp only [realise, Int.toNat_natCast] at h
    simpa using h

omit [NeZero k] in
theorem hidden_injection (p : ℕ → ZMod k) : Function.Injective (realise p) := by
  intro u v e
  funext n
  have h := congrArg (fun w : Tape k => (w n).2) e
  simpa [realise] using h


omit [NeZero k] in
theorem gap (p : ℕ → ZMod k) (u : ℕ → ℕ) (n : ℕ) :
    height ((shift k)^[n] (realise p u)) + 1 =
    (p (n+1) - p n - 1).val + k * u n + 1 := by
  simp [height, position, realise]

def winding (w : Tape k) : ℕ → ℕ := fun n => (w n).2

omit [NeZero k] in
theorem retract (p : ℕ → ZMod k) : Function.LeftInverse winding (realise p) := by
  intro u
  funext n
  simp [winding, realise]

omit [NeZero k] in
theorem embedding [TopologicalSpace (ZMod k)] (p : ℕ → ZMod k) :
    Topology.IsEmbedding (realise p) := by
  have hc : Continuous (realise p) := continuous_pi fun j =>
    continuous_const.prodMk (continuous_apply j.toNat)
  have hd : Continuous (winding (k:=k)) := continuous_pi fun n =>
    (continuous_apply (n : ℤ)).snd
  exact (retract p).isEmbedding hd hc


-- A finite family of reference periods can be enlarged without eliminating ambiguity.
theorem finite_bank (P : Finset ℕ) (u : X → ℕ) (x : X)
    (m : ℕ) (hm : m ∈ P) (z : ZMod m) :
    phases F (fun y => r y + (∏ d ∈ P, d) * u y) z x = phases F r z x := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b,hb⟩ := Finset.dvd_prod_of_mem (fun i : ℕ => i) hm
    rw [phases, phases, ih]
    simp [hb]

theorem unbounded_bank (P : Set ℕ) (large : ∀ n : ℕ, ∃ m ∈ P, n < m)
    (s : X → ℕ) (x : X)
    (h : ∀ m ∈ P, phases F r (0 : ZMod m) x = phases F s (0 : ZMod m) x)
    (n : ℕ) : r (F^[n] x) = s (F^[n] x) := by
  obtain ⟨m,hm,l⟩ := large (max (r (F^[n] x)) (s (F^[n] x)))
  obtain ⟨lr,ls⟩ := max_lt_iff.mp l
  have : NeZero m := ⟨by omega⟩
  have e : (r (F^[n] x) : ZMod m) = (s (F^[n] x) : ZMod m) := by
    rw [← difference F r x (0 : ZMod m) n, ← difference F s x (0 : ZMod m) n, h m hm]
  simpa only [ZMod.val_natCast_of_lt lr, ZMod.val_natCast_of_lt ls] using congrArg ZMod.val e


-- Even the infinite period bank has no continuous exact decoder.
open Filter Topology
abbrev Bank := (m : ℕ) → ZMod (m+1)
def residues (n : ℕ) : Bank := fun _ => n

theorem alias_limit (n : ℕ) :
    Tendsto (fun j : ℕ => residues (n + j.factorial)) atTop (𝓝 (residues n)) := by
  apply tendsto_pi_nhds.mpr
  intro m
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (m+1)] with j hj
  obtain ⟨b,hb⟩ := Nat.dvd_factorial (Nat.succ_pos m) hj
  simp [residues, hb, Nat.cast_mul, Nat.cast_add]

theorem unstable (read : Bank → ℕ) (exactRead : ∀ n, read (residues n) = n)
    (n : ℕ) : ¬ ContinuousAt read (residues n) := by
  intro hc
  have h := hc.tendsto.comp (alias_limit n)
  have lim : Tendsto (fun j : ℕ => n + j.factorial) atTop (𝓝 n) := by
    simpa [Function.comp_def, exactRead] using h
  have ev : ∀ᶠ a in 𝓝 n, a = n := by simp [nhds_discrete]
  obtain ⟨j,hj⟩ := (lim.eventually ev).exists
  have := Nat.factorial_pos j
  change n + j.factorial = n at hj
  omega

end DeepThought.EventPhase
