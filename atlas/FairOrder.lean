import Mathlib

/-!
A clock-free task with an externally supplied order of local events.
First, a fair order that prevents any multi-hop computation. Second,
a finite pattern that forces every reachable success to be visited.
-/
namespace DeepThought.FairOrder
open scoped Classical
noncomputable section

variable {I J Q O : Type}

/-- A sweep on a colour class. Each gate depends on the other colour,
and permutes just its own symbol. -/
def sweep (g : (I → Q) → J → Equiv.Perm Q) :
    (I → Q) × (J → Q) → (I → Q) × (J → Q) :=
  fun s => (s.1, fun j => g s.1 j (s.2 j))

theorem passes (g : (I → Q) → J → Equiv.Perm Q)
    (x : I → Q) (y : J → Q) (k : ℕ) :
    (sweep g)^[k] (x, y) = (x, fun j => (g x j ^ k) (y j)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply', ih, pow_succ']
    rfl

theorem returns [Fintype Q] (g : (I → Q) → J → Equiv.Perm Q)
    (x : I → Q) (y : J → Q) :
    (sweep g)^[Nat.factorial (Fintype.card Q)] (x, y) = (x, y) := by
  rw [passes, ← Fintype.card_perm]
  simp only [pow_card_eq_one]
  rfl

/-- A whole block consists of one packet of each colour, in sequence. -/
def block [Fintype Q] (b : (J → Q) → I → Equiv.Perm Q)
    (w : (I → Q) → J → Equiv.Perm Q) (s : (I → Q) × (J → Q)) :=
  let l := Nat.factorial (Fintype.card Q)
  (sweep w)^[l] (Prod.swap ((sweep b)^[l] s.swap))

theorem repeatBlock [Fintype Q] (b : (J → Q) → I → Equiv.Perm Q)
    (w : (I → Q) → J → Equiv.Perm Q) (s : (I → Q) × (J → Q)) (n : ℕ) :
    (block b w)^[n] s = s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    rcases s with ⟨x,y⟩
    simp [block, returns]

/-- White register j after k white passes in block n. While black
runs, this register simply retains its block-start value. -/
def observed [Fintype Q] (b : (J → Q) → I → Equiv.Perm Q)
    (w : (I → Q) → J → Equiv.Perm Q) (j : J) (x : I → Q) (y : J → Q)
    (n k : ℕ) : Q :=
  let s := (block b w)^[n] (x, y)
  let l := Nat.factorial (Fintype.card Q)
  ((sweep w)^[k] (Prod.swap ((sweep b)^[l] s.swap))).2 j

theorem localTrace [Fintype Q] (b : (J → Q) → I → Equiv.Perm Q)
    (w : (I → Q) → J → Equiv.Perm Q) (j : J) (x : I → Q) (y : J → Q)
    (n k : ℕ) : observed b w j x y n k = (w x j ^ k) (y j) := by
  simp only [observed, repeatBlock, Prod.swap_prod_mk, returns]
  rw [passes]

/-- Any initially fixed output that eventually answers and never lies
on this fair order must factor through what its gate can see. -/
theorem necessary [Fintype Q] {V : Type}
    (b : (J → Q) → I → Equiv.Perm Q) (w : (I → Q) → J → Equiv.Perm Q)
    (j : J) (y : J → Q) (view : (I → Q) → V)
    (locality : ∀ x z, view x = view z → w x j = w z j)
    (answer : Q → Option O) (task : (I → Q) → O)
    (live : ∀ x, ∃ n k, k ≤ Nat.factorial (Fintype.card Q) ∧
      answer (observed b w j x y n k) = some (task x))
    (safe : ∀ x n k a, k ≤ Nat.factorial (Fintype.card Q) →
      answer (observed b w j x y n k) = some a → a = task x)
    (x z : I → Q) (h : view x = view z) : task x = task z := by
  obtain ⟨n,k,hk,ha⟩ := live x
  apply safe z n k _ hk
  rwa [localTrace, ← locality x z h, ← localTrace b w j x y n k]

/-- With frozen inputs, exchange blank and the local answer on each
visit. A second visit undoes the first. -/
theorem localAnswer (v : O) (k : ℕ) :
    let p := Equiv.swap (none : Option O) (some v)
    (p ^ (2*k)) none = none ∧ (p ^ (2*k+1)) none = some v := by
  dsimp only
  rw [pow_succ', pow_mul, sq, Equiv.swap_mul_self, one_pow, mul_one]
  exact ⟨rfl, Equiv.swap_apply_left _ _⟩

variable {S A P : Type} (act : A → Equiv.Perm S)

/-- A word lists local activations in their order of occurrence. -/
def run : List A → Equiv.Perm S
  | [] => 1
  | a :: w => run w * act a

theorem append (u v : List A) :
    run act (u ++ v) = run act v * run act u := by
  induction u with
  | nil => simp [run]
  | cons a u ih => simp only [List.cons_append, run, ih, mul_assoc]

theorem copyWord (w : List A) (k : ℕ) :
    run act (List.replicate k w).flatten = run act w ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, List.flatten_cons, append, ih, pow_succ]

/-- Repeating the same events can undo a finite reversible history.
The schedule alphabet need not supply inverse moves. -/
theorem rewind [Fintype S] (w : List A) :
    ∃ u, run act (w ++ u) = 1 := by
  let d := Fintype.card (Equiv.Perm S)
  have hd : 0 < d := Fintype.card_pos
  refine ⟨(List.replicate (d - 1) w).flatten, ?_⟩
  rw [append, copyWord, ← pow_succ, Nat.sub_add_cancel hd]
  exact pow_card_eq_one

/-- Success can occur at any prefix, including the beginning.
Each label can demand its own target. -/
def visits (good : P → S → Prop) (p : P) (s : S) (w : List A) : Prop :=
  ∃ u v, w = u ++ v ∧ good p (run act u s)

theorem extend {good : P → S → Prop} {p : P} {s : S} {w : List A}
    (h : visits act good p s w) (tail : List A) :
    visits act good p s (w ++ tail) := by
  obtain ⟨u,v,rfl,hg⟩ := h
  exact ⟨u, v ++ tail, List.append_assoc _ _ _, hg⟩

/-- A single word serves the entire finite family, even when the
successful prefixes for distinct preparations occur at different places. -/
theorem commonWord [Fintype S] (good : P → S → Prop)
    (pairs : Finset (P × S))
    (can : ∀ z ∈ pairs, ∃ u, good z.1 (run act u z.2)) :
    ∃ w, ∀ z ∈ pairs, visits act good z.1 z.2 w := by
  induction pairs using Finset.induction_on with
  | empty => exact ⟨[], by simp⟩
  | insert z pairs _ ih =>
    obtain ⟨w,hw⟩ := ih (fun r h => can r (Finset.mem_insert_of_mem h))
    obtain ⟨u,hu⟩ := rewind act w
    obtain ⟨v,hv⟩ := can z (Finset.mem_insert_self _ _)
    refine ⟨w ++ (u ++ v), ?_⟩
    intro r hr
    rcases Finset.mem_insert.mp hr with h | h
    · subst r
      refine ⟨(w ++ u) ++ v, [], by simp, ?_⟩
      rw [append, hu, mul_one]
      exact hv
    · exact extend act (hw r h) _

/-- A word which works even after an arbitrarily ordered prehistory
exists iff each specified input can reach its own answer at all. -/
theorem afterAnyPast [Fintype S] [Fintype P] (init : P → S) (good : P → S → Prop) :
    (∀ p, ∃ u, good p (run act u (init p))) ↔
    ∃ w, ∀ (p : P) (past : List A), visits act good p (run act past (init p)) w := by
  constructor
  · intro h
    let pairs := Finset.univ.filter (fun z : P × S => ∃ u, good z.1 (run act u z.2))
    obtain ⟨w,hw⟩ := commonWord act good pairs (fun _ hz => (Finset.mem_filter.mp hz).2)
    refine ⟨w, ?_⟩
    intro p past
    apply hw (p, run act past (init p))
    obtain ⟨r,hr⟩ := rewind act past
    obtain ⟨v,hv⟩ := h p
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, r ++ v, ?_⟩
    change good p (run act (r ++ v) (run act past (init p)))
    rw [← Equiv.Perm.mul_apply, ← append, ← List.append_assoc, append, hr, mul_one]
    exact hv
  · rintro ⟨w,hw⟩ p
    obtain ⟨u,_,_,hu⟩ := hw p []
    exact ⟨u,hu⟩

end
end DeepThought.FairOrder
