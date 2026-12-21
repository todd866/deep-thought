import Mathlib
namespace DeepThought.RouteDimension

variable {X V P : Type*}

/-- All routes start from a fixed preparation and finish at the same visible reading. -/
def Independent (endpt : P → X) (view : X → V) (v : V) {n : ℕ}
    (ask : Fin n → X → Bool) :=
  ∀ b : Fin n → Bool, ∃ p, view (endpt p) = v ∧ ∀ i, ask i (endpt p) = b i

theorem capacity (endpt : P → X) (view : X → V) (v : V) {n : ℕ}
    (ask : Fin n → X → Bool) (h : Independent endpt view v ask)
    {M : Type*} [Fintype M] (save : X → M) (read : Fin n → M → Bool)
    (correct : ∀ p, view (endpt p) = v → ∀ i, read i (save (endpt p)) = ask i (endpt p)) :
    2^n ≤ Fintype.card M := by
  have onto : Function.Surjective (fun m : M => fun i => read i m) := by
    intro b
    obtain ⟨p,hv,q⟩ := h b
    exact ⟨save (endpt p),funext fun i => (correct p hv i).trans (q i)⟩
  simpa using Fintype.card_le_of_surjective _ onto

/-- A visible state suffices for prediction exactly when all compatible paths agree. -/
theorem factor (endpt : P → X) (view : X → V) (ask : X → Bool) :
    (∃ predict : V → Bool, ∀ p, predict (view (endpt p)) = ask (endpt p)) ↔
    ∀ p q, view (endpt p) = view (endpt q) → ask (endpt p) = ask (endpt q) := by
  classical
  constructor
  · rintro ⟨f,h⟩ p q a
    rw [← h p,← h q,a]
  intro h
  refine ⟨fun v => decide (∃ q, view (endpt q) = v ∧ ask (endpt q) = true),?_⟩
  intro p
  cases e : ask (endpt p) with
  | false =>
    have z : ¬ ∃ q, view (endpt q) = view (endpt p) ∧ ask (endpt q) = true := by
      rintro ⟨q,a,b⟩
      simpa [e,b] using h q p a
    simp [z]
  | true => exact decide_eq_true ⟨p,rfl,e⟩

abbrev State (n : ℕ) := Bool × (Fin n → Bool)
variable {n : ℕ}

/-- A context crossing toggles a chosen mask. The zero mask is the plain return. -/
def cross (b : Fin n → Bool) : Equiv.Perm (State n) where
  toFun x := (!x.1,fun i => x.2 i ^^ b i)
  invFun x := (!x.1,fun i => x.2 i ^^ b i)
  left_inv := by rintro ⟨a,z⟩; simp
  right_inv := by rintro ⟨a,z⟩; simp

/-- A reversible query copies one hidden coordinate onto the visible bit by XOR. -/
def probe (i : Fin n) : Equiv.Perm (State n) where
  toFun x := (x.1 ^^ x.2 i,x.2)
  invFun x := (x.1 ^^ x.2 i,x.2)
  left_inv := by rintro ⟨a,z⟩; simp
  right_inv := by rintro ⟨a,z⟩; simp

def loop (b : Fin n → Bool) : State n :=
  cross (fun _ => false) (cross b (false,fun _ => false))

theorem returned (b : Fin n → Bool) : loop b = (false,b) := by
  simp [loop,cross]

theorem full (n : ℕ) : Independent (loop (n := n)) Prod.fst false
    (fun i x => (probe i x).1) := by
  intro b
  refine ⟨b,?_⟩
  simp [returned,probe]

theorem exact_limit {k : ℕ} (ask : Fin k → State n → Bool)
    (h : Independent (loop (n := n)) Prod.fst false ask) : k ≤ n := by
  have a := capacity _ _ _ _ h Prod.snd (fun i z => ask i (false,z))
    (by intro p _ i; simp [returned])
  simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at a
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp a

theorem no_prediction (i : Fin n) :
    ¬ ∃ f : Bool → Bool, ∀ b : Fin n → Bool, f (loop b).1 = (probe i (loop b)).1 := by
  rintro ⟨f,h⟩
  have a := h (fun _ => false)
  have b := h (fun _ => true)
  simp [returned,probe] at a b
  simp [a] at b

/-- At each coordinate either make a plain excursion or toggle only that bit. -/
def visit (b : Fin n → Bool) (x : State n) (j : Fin n) : State n :=
  cross (fun _ => false) (cross (fun i => if i = j then b j else false) x)

theorem visits (b : Fin n → Bool) (l : List (Fin n)) (hl : l.Nodup) :
    l.foldl (visit b) (false,fun _ => false) =
      (false, fun i => if i ∈ l then b i else false) := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l j ih =>
    simp only [List.nodup_append,List.nodup_singleton,
      true_and] at hl
    rw [List.foldl_append,ih hl.1]
    simp only [List.foldl_cons,List.foldl_nil,visit,cross,Equiv.coe_fn_mk]
    apply Prod.ext
    · rfl
    funext i
    by_cases eq : i = j
    · subst i
      have hj : j ∉ l := fun a => hl.2 j a j (by simp) rfl
      simp [hj]
    simp [eq]

theorem local_realization (b : Fin n → Bool) :
    (List.finRange n).foldl (visit b) (false,fun _ => false) = loop b := by
  rw [visits b _ (List.nodup_finRange n),returned]
  simp
end DeepThought.RouteDimension
