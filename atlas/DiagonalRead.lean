import RelayStream
namespace DeepThought.DiagonalRead
open DeepThought.TritRelay DeepThought.RelayStream

-- Only the downstream rule matters. The boundary can be driven arbitrarily.
def Path (x : ℕ → ℕ → T) : Prop :=
  ∀ i t, x (i+1) (t+1) = next (wire (x i t)) (x (i+1) t)

theorem local_cancel (b : Bool) (x y : T) : next b x = next b y ↔ x = y := by
  cases b <;> simp [next]

theorem triangle {x y : ℕ → ℕ → T} (hx : Path x) (hy : Path y) (n : ℕ) :
    (∀ i, i ≤ n → x i i = y i i) ↔ (∀ i, i ≤ n → x i 0 = y i 0) := by
  have line : ∀ i, (∀ j, j < i → ∀ t, t ≤ j → x j t = y j t) →
      ∀ t, t ≤ i → (x i t = y i t ↔ x i 0 = y i 0) := by
    intro i up t
    induction t with
    | zero => simp
    | succ t ih =>
      intro ht
      cases i with
      | zero => omega
      | succ i =>
        rw [hx, hy, up i (by omega) t (by omega), local_cancel, ih (by omega)]
  constructor
  · intro h
    suffices ∀ i, i ≤ n → ∀ t, t ≤ i → x i t = y i t from fun i hi => this i hi 0 (by omega)
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi t ht
      have a := line i (fun j hj => ih j hj (by omega))
      exact (a t ht).mpr ((a i le_rfl).mp (h i hi))
  · intro h
    suffices ∀ i, i ≤ n → ∀ t, t ≤ i → x i t = y i t from fun i hi => this i hi i le_rfl
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi t ht
      exact (line i (fun j hj => ih j hj (by omega)) t ht).mpr (h i hi)

def run (s : ℕ → T) : ℕ → ℕ → T
  | i, 0 => s i
  | 0, t+1 => run s 0 t + 1
  | i+1, t+1 => next (wire (run s i t)) (run s (i+1) t)
termination_by _ t => t

theorem runs (s : ℕ → T) : Path (run s) := by
  intro i t
  rw [run]

def pad {k : ℕ} (s : Fin k → T) (i : ℕ) : T :=
  if h : i < k then s ⟨i,h⟩ else 0

def diagonal {k : ℕ} (s : Fin k → T) (i : Fin k) := run (pad s) i.val i.val

theorem lossless (k : ℕ) : Function.Bijective (@diagonal k) := by
  apply Finite.injective_iff_bijective.mp
  intro s u e
  funext i
  have a := (triangle (runs (pad s)) (runs (pad u)) i.val).mp
    (fun j hj => congrFun e ⟨j, by omega⟩) i.val le_rfl
  simpa [run, pad, i.isLt] using a

theorem agreement {x : ℕ → ℕ → T} (hx : Path x) (n : ℕ) :
    (∀ i, i ≤ n → x i i = 1) ↔ (∀ i, i ≤ n → x i 0 = 1) :=
  triangle hx (y := fun _ _ => 1) (by intro i t; rfl) n

-- A one-bit pipeline. At startup no message has arrived from the left.
def pulse (x : ℕ → ℕ → T) : ℕ → ℕ → Bool
  | 0, t => decide (x 0 t = 1)
  | _+1, 0 => false
  | i+1, t+1 => pulse x i t && decide (x (i+1) (t+1) = 1)

theorem travelling (x : ℕ → ℕ → T) (n t : ℕ) :
    pulse x n (t+n) = true ↔ ∀ i, i ≤ n → x i (t+i) = 1 := by
  induction n with
  | zero => simp [pulse]
  | succ n ih =>
    rw [← Nat.add_assoc, pulse, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro ⟨a,b⟩ i hi
      by_cases e : i = n+1
      · subst i; rwa [← Nat.add_assoc]
      exact a i (by omega)
    · intro h
      exact ⟨fun i hi => h i (by omega), by simpa [Nat.add_assoc] using h (n+1) le_rfl⟩

theorem detect (x : ℕ → ℕ → T) (hx : Path x) (n t : ℕ) :
    pulse x n (t+n) = true ↔ ∀ i, i ≤ n → x i t = 1 := by
  rw [travelling]
  exact agreement (x := fun i j => x i (t+j)) (by
    intro i j
    simp only [← Nat.add_assoc]
    exact hx i (t+j)) n

theorem first_window (n t : ℕ) (ht : t < L n) :
    pulse fromZero n (t+n) = true ↔ t = L n/2 := by
  rw [detect _ (fun i j => (local_rule i j).2), ← trigger n t ht]
  exact forall_congr' fun i => forall_congr' fun hi => by rw [consistent i n t hi]

theorem startup (x : ℕ → ℕ → T) (n t : ℕ) (h : t < n) : pulse x n t = false := by
  induction n generalizing t with
  | zero => omega
  | succ n ih =>
    cases t with
    | zero => rfl
    | succ t => simp [pulse, ih t (by omega)]

-- Every binary pass/fail stream is physically realisable on some initial prefix.
theorem all_inputs (k : ℕ) (b : Fin k → Bool) :
    ∃ s : Fin k → T, ∀ i, decide (diagonal s i = 1) = b i := by
  obtain ⟨s,h⟩ := (lossless k).2 (fun i => if b i then 1 else 0)
  refine ⟨s, fun i => ?_⟩
  rw [h]
  dsimp only
  by_cases e : b i = true <;> simp [e]

end DeepThought.DiagonalRead
