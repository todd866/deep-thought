import ParityProof

namespace DeepThought.ParityQuery

open DeepThought.ParityProof

/-- The parity assignment encoded by the set bits of `w`: bit `i` of `w` selects position `i`. -/
def evalWord (w : Nat) : Nat → Bool :=
  parity (fun _ => true) ((List.range w.log2.succ).filter (fun i => w.testBit i))

/-- A linear assignment with `f 0 = false` that satisfies every row. -/
def Model (rows : List (Nat × Bool)) (f : Nat → Bool) : Prop :=
  f 0 = false ∧ (∀ x y, f (x ^^^ y) = (f x ^^ f y)) ∧ Sat rows f

/-- Some model exists, and every model gives bit `b` at `q`. -/
def Forced (rows : List (Nat × Bool)) (q : Nat) (b : Bool) : Prop :=
  (∃ f, Model rows f) ∧ ∀ f, Model rows f → f q = b

/-- Both bit values occur at `q` among the models. -/
def OpenBit (rows : List (Nat × Bool)) (q : Nat) : Prop :=
  ∀ b : Bool, ∃ f, Model rows f ∧ f q = b

/-- `w` satisfies every row. -/
def fits (rows : List (Nat × Bool)) (w : Nat) : Bool :=
  List.all rows (fun r => evalWord w r.1 = r.2)

/-- A fitting word gives a concrete model. -/
theorem model_of_fits (rows : List (Nat × Bool)) (w : Nat) (h : fits rows w = true) :
    Model rows (evalWord w) := by
  have hall : List.all rows (fun r => evalWord w r.1 = r.2) = true := h
  have hsat : ∀ r ∈ rows, evalWord w r.1 = r.2 := by
    intro r hr
    exact of_decide_eq_true (List.all_eq_true.mp hall r hr)
  exact ⟨parity_zero _ _, parity_xor _ _, hsat⟩

/-- A row-included witness combining to `(q, b)` forces `f q = b` in every model. -/
theorem forceBit (rows witness : List (Nat × Bool)) (q : Nat) (b : Bool) (w : Nat)
    (ok : fits rows w = true) (inc : ∀ r ∈ witness, r ∈ rows)
    (eq : combine witness = (q, b)) : Forced rows q b := by
  have hm : Model rows (evalWord w) := model_of_fits rows w ok
  refine ⟨⟨evalWord w, hm⟩, ?_⟩
  intro g hg
  obtain ⟨hgz, hgl, hgs⟩ := hg
  have hG := combine_linear g hgz hgl witness (fun r hr => hgs r (inc r hr))
  rw [eq] at hG
  exact hG

/-- Two fitting words differing at `q` show the bit at `q` is open. -/
theorem openBit (rows : List (Nat × Bool)) (q u v : Nat) (hu : fits rows u = true)
    (hv : fits rows v = true) (eu : evalWord u q = false) (ev : evalWord v q = true) :
    OpenBit rows q := by
  intro b
  cases b with
  | true => exact ⟨evalWord v, model_of_fits rows v hv, ev⟩
  | false => exact ⟨evalWord u, model_of_fits rows u hu, eu⟩

/-- An open bit cannot be forced to either value. -/
theorem openBit_not_forced (rows : List (Nat × Bool)) (q : Nat) (b : Bool)
    (h : OpenBit rows q) : ¬ Forced rows q b := by
  rintro ⟨_, hall⟩
  obtain ⟨f, hm, hq⟩ := h (!b)
  rw [hall f hm] at hq
  cases b <;> simp at hq

end DeepThought.ParityQuery
