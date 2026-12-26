import Mathlib
namespace DeepThought.PeakMemory
open Finset
variable {S : Type} [DecidableEq S]

-- true denotes the high-water mark, false denotes one unit behind.
def reach (u d : S → S) (s : S) : ℕ → Finset S × Finset S
  | 0 => ({s}, ∅)
  | n+1 => let r := reach u d s n
           ((r.1 ∪ r.2).image u, r.1.image d)

def Exact (u d : S → S) (s : S) (pulse : S → Bool) (N : ℕ) :=
  ∀ n ≤ N, (∀ x ∈ (reach u d s n).1, pulse x = true) ∧
            (∀ x ∈ (reach u d s n).2, pulse x = false)

variable {u d : S → S} {s : S} {pulse : S → Bool} {N : ℕ}

theorem separate (h : Exact u d s pulse N) {n : ℕ} (hn : n ≤ N) :
    Disjoint (reach u d s n).1 (reach u d s n).2 := by
  apply disjoint_left.mpr
  intro x a b
  have t := (h n hn).1 x a
  rw [(h n hn).2 x b] at t
  contradiction

theorem sizes (h : Exact u d s pulse N) (hu : Function.Injective u)
    (hd : Function.Injective d) (n : ℕ) (hn : n ≤ N) :
    (reach u d s n).1.card = Nat.fib (n+1) ∧
    (reach u d s n).2.card = Nat.fib n := by
  induction n with
  | zero => simp [reach]
  | succ n ih =>
    have le : n ≤ N := by omega
    obtain ⟨a,b⟩ := ih le
    simp only [reach,card_image_of_injective _ hu,card_image_of_injective _ hd,
      card_union_of_disjoint (separate h le),a,b]
    rw [Nat.fib_add_two,add_comm (Nat.fib n)]
    exact ⟨rfl,trivial⟩

theorem capacity [Fintype S] (h : Exact u d s pulse N) (hu : Function.Injective u)
    (hd : Function.Injective d) : Nat.fib (N+2) ≤ Fintype.card S := by
  have bound := card_le_univ ((reach u d s N).1 ∪ (reach u d s N).2)
  obtain ⟨a,b⟩ := sizes h hu hd N le_rfl
  rw [card_union_of_disjoint (separate h le_rfl),a,b,add_comm,← Nat.fib_add_two] at bound
  exact bound

theorem impossible [Fintype S] (hu : Function.Injective u) (hd : Function.Injective d) :
    ¬ ∀ n, Exact u d s pulse n := by
  intro h
  have lower (n : ℕ) : n+1 ≤ Nat.fib (n+2) := by
    induction n with
    | zero => decide
    | succ n ih =>
      have pos := Nat.fib_pos.mpr (Nat.succ_pos n)
      rw [Nat.fib_add_two]
      change 1 ≤ Nat.fib (n+1) at pos
      change n+1+1 ≤ Nat.fib (n+1) + Nat.fib (n+2)
      exact (Nat.add_comm (n+1) 1).le.trans (Nat.add_le_add pos ih)
  have t := capacity (h (Fintype.card S)) hu hd
  have z := lower (Fintype.card S)
  omega

-- With merging allowed a peak flag suffices, even for an unlimited run.
theorem one_bit (n : ℕ) : Exact (fun _ => true) (fun _ => false) true id n := by
  intro k _
  cases k <;> simp [reach]


-- The lossless rewrite of a down-step. Only a peak can take it.
def retreat : Equiv.Perm (Bool × Bool) where
  toFun p := (!p.1,p.2)
  invFun p := (!p.1,p.2)
  left_inv := by intro p; simp
  right_inv := by intro p; simp

theorem retreat_peak : retreat (true,false) = (false,false) := rfl

def write : Equiv.Perm (Bool × Bool) := (Equiv.prodComm Bool Bool).trans retreat

theorem write_fresh (peak : Bool) : write (peak,false) = (true,peak) := rfl

-- Signed position is the number of pulses less a one-unit deficit.
def position (k : ℤ) (peak : Bool) : ℤ := if peak then k else k-1

theorem advance (k : ℤ) (peak : Bool) :
    position (k + if peak then 1 else 0) true = position k peak + 1 := by
  cases peak <;> simp [position]

theorem back (k : ℤ) : position k false = position k true - 1 := rfl

-- Newest input first. The terminal flag identifies the last input,
-- then the corresponding inverse recovers the previous internal state.
variable (U D : Equiv.Perm S)

def run (start : S) : List Bool → S
  | [] => start
  | c :: cs => (if c then U else D) (run start cs)

def legal : List Bool → Prop
  | [] => True
  | c :: cs => legal cs ∧ (c = false → cs.headD true = true)

theorem flag (h : Exact U D s pulse N) (cs : List Bool)
    (ok : legal cs) (len : cs.length ≤ N) :
    let q := run U D s cs
    let r := reach U D s cs.length
    (q ∈ r.1 ∧ cs.headD true = true ∨ q ∈ r.2 ∧ cs.headD true = false) ∧
      pulse q = cs.headD true := by
  induction cs with
  | nil =>
    have t := (h 0 (by omega)).1 s (by simp [reach])
    simp [run,reach,t]
  | cons c cs ih =>
    simp only [List.length_cons] at len
    obtain ⟨prev,_⟩ := ih ok.1 (by omega)
    have e := h _ len
    cases c with
    | false =>
      have p := ok.2 rfl
      have m : run U D s cs ∈ (reach U D s cs.length).1 := by
        rcases prev with ⟨a,_⟩|⟨_,b⟩
        · exact a
        · rw [p] at b; contradiction
      have t : run U D s (false::cs) ∈ (reach U D s (cs.length+1)).2 := by
        simpa only [run, Bool.false_eq_true, ↓reduceIte,reach] using
          (mem_image_of_mem D m)
      exact ⟨Or.inr ⟨t,rfl⟩,e.2 _ t⟩
    | true =>
      have m : run U D s cs ∈ (reach U D s cs.length).1 ∪ (reach U D s cs.length).2 :=
        mem_union.mpr (prev.imp And.left And.left)
      have t : run U D s (true::cs) ∈ (reach U D s (cs.length+1)).1 := by
        simpa only [run, ↓reduceIte,reach] using (mem_image_of_mem U m)
      exact ⟨Or.inl ⟨t,rfl⟩,e.1 _ t⟩

def rewind (read : S → Bool) : ℕ → S → List Bool
  | 0, _ => []
  | n+1, q => read q :: rewind read n ((if read q then U else D).symm q)

theorem retained (h : Exact U D s pulse N) (cs : List Bool)
    (ok : legal cs) (len : cs.length ≤ N) :
    rewind U D pulse cs.length (run U D s cs) = cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have t : pulse (run U D s (c::cs)) = c := (flag U D h _ ok len).2
    rw [List.length_cons, rewind,t,run,Equiv.symm_apply_apply,ih ok.1 (by simp at len; omega)]

end DeepThought.PeakMemory
