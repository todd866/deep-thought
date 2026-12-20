import TripleSensor
namespace DeepThought.FourthBlind
open DeepThought.PairSensor DeepThought.TripleSensor DeepThought.Selector
noncomputable section
variable {n b : ℕ} {r : Bits n → Bits b} {alarm : Bits b → (Fin n → Tag) → Bool}

def near (r : Bits n → Bits b) (x : Bits n) (v : Bits b) :=
  ∃ i, r (tip x i) = v

theorem undo (x : Bits n) (i : Fin n) : tip (tip x i) i = x := by
  funext d
  have two : ∀ a : ZMod 2, a + a = 0 := by decide
  simp only [tip, Pi.add_apply, add_assoc, two, add_zero]

theorem commute (x : Bits n) (i j : Fin n) :
    tip (tip x i) j = tip (tip x j) i := add_right_comm _ _ _

theorem uniqueSite (h : TripleSensor.Works r alarm) (x : Bits n) :
    Function.Injective (fun i => r (tip x i)) := by
  intro i j e
  exact (distinct h x i j none (by simpa [step] using e)).1

def around (x : Bits n) (p : Fin n) (u : Bool × Fin n) :=
  tip (if u.1 then tip x p else x) u.2

theorem disjoint (h : TripleSensor.Works r alarm) (x : Bits n) (p i j : Fin n) :
    r (tip x i) ≠ r (tip (tip x p) j) := by
  rw [commute]
  intro e
  exact Option.some_ne_none p (distinct h x i j (some p) e).2

theorem cover (h : TripleSensor.Works r alarm) (sat : 2*n = 2^b)
    (x : Bits n) (p : Fin n) : Function.Bijective (fun u => r (around x p u)) := by
  have size : Fintype.card (Bool × Fin n) = Fintype.card (Bits b) := by
    simpa [Bits,ZMod.card] using sat
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,size⟩
  rintro ⟨a,i⟩ ⟨d,j⟩ e
  cases a <;> cases d <;> simp only [around, Bool.false_eq_true, ↓reduceIte] at e
  · rw [uniqueSite h x e]
  · exact (disjoint h x p i j e).elim
  · exact (disjoint h x p j i e.symm).elim
  · rw [uniqueSite h (tip x p) e]

theorem alternate (h : TripleSensor.Works r alarm) (sat : 2*n = 2^b)
    (x : Bits n) (p : Fin n) (v : Bits b) :
    near r (tip x p) v ↔ ¬ near r x v := by
  constructor
  · rintro ⟨j,hj⟩ ⟨i,hi⟩
    exact disjoint h x p i j (hi.trans hj.symm)
  · intro e
    obtain ⟨⟨a,i⟩,hi⟩ := (cover h sat x p).2 v
    cases a
    · exact (e ⟨i,hi⟩).elim
    · exact ⟨i,hi⟩

theorem different (h : TripleSensor.Works r alarm) (x : Bits n) (i j : Fin n)
    (eq : r (tip (tip x i) j) = r x) : i = j := by
  apply uniqueSite h (tip x i)
  change r (tip (tip x i) i) = r (tip (tip x i) j)
  rw [undo,eq]

theorem completion (h : TripleSensor.Works r alarm) (sat : 2*n = 2^b)
    (x : Bits n) (i j k : Fin n) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    ∃! l, l ≠ i ∧ l ≠ j ∧ l ≠ k ∧ r (tip (tip (tip (tip x i) j) k) l) = r x := by
  have hit : near r (tip (tip (tip x i) j) k) (r x) := by
    rw [alternate h sat, alternate h sat, not_not]
    exact ⟨i, by rw [undo]⟩
  obtain ⟨l,el⟩ := hit
  refine ⟨l, ⟨?_,?_,?_,el⟩, ?_⟩
  · rintro rfl
    rw [commute _ k l, commute _ j l, undo] at el
    exact jk (different h x _ _ el)
  · rintro rfl
    rw [commute _ k l, undo] at el
    exact ik (different h x _ _ el)
  · rintro rfl
    rw [undo] at el
    exact ij (different h x _ _ el)
  · rintro m ⟨_,_,_,em⟩
    exact uniqueSite h _ (em.trans el.symm)

theorem silent (h : TripleSensor.Works r alarm) (x y : Bits n) (p : Fin n)
    (eq : r y = r x) :
    alarm (r x) (batch (switches x y) (cells x)) = false := by
  have d := h (tip y p) p p none
  rw [response,undo,show step (n := n) none = 0 from rfl,add_zero] at d
  rw [response,← eq,d]
  simp

def walk (x : Bits n) : List (Fin n) → Bits n
  | [] => x
  | i :: rest => walk (tip x i) rest

/-- The set of neighbour labels at a fixed reference decodes the parity
of every walk from that reference, including walks with repeated sites. -/
theorem parity (h : TripleSensor.Works r alarm) (sat : 2*n = 2^b)
    (x : Bits n) (w : List (Fin n)) :
    near r x (r (walk x w)) ↔ w.length % 2 = 1 := by
  induction w generalizing x with
  | nil =>
    simp only [walk, List.length_nil]
    constructor
    · rintro ⟨i,e⟩
      exact (disjoint h x i i i (by rw [undo]; exact e)).elim
    · intro e; contradiction
  | cons i w ih =>
    rw [walk,List.length_cons]
    have a := ih (tip x i)
    rw [alternate h sat] at a
    rw [← not_iff_not, a]
    omega

theorem oddVisible (h : TripleSensor.Works r alarm) (sat : 2*n = 2^b)
    (x : Bits n) (w : List (Fin n)) (odd : w.length % 2 = 1) :
    r (walk x w) ≠ r x := by
  intro e
  have a := (parity h sat x w).mpr odd
  rw [e] at a
  have d := (parity h sat x []).mp a
  contradiction
end
end DeepThought.FourthBlind
