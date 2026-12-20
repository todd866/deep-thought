import PhaseDensity

namespace DeepThought.PhaseChain
noncomputable section
open Classical
variable {V : Type} [Fintype V] [DecidableEq V]

abbrev Chain (V : Type) := Finset V → ZMod 2

def supported (P : Finset V → Prop) (c : Chain V) := ∀ s, c s ≠ 0 → P s
def pureSize (r : ℕ) (c : Chain V) := ∀ s, c s ≠ 0 → s.card = r

def term (c : Chain V) (s : Finset V) (v : V) : ZMod 2 :=
  if v ∈ s then 0 else c (insert v s)

def boundary (c : Chain V) : Chain V := fun s => ∑ v, term c s v

def cone (a : V) (c : Chain V) : Chain V :=
  fun s => if a ∈ s then c (s.erase a) else 0

theorem twice (x : ZMod 2) : x+x = 0 := by revert x; decide

theorem square (c : Chain V) : boundary (boundary c) = 0 := by
  funext s
  let f (i j : V) := if i ∈ s then (0 : ZMod 2) else term c (insert i s) j
  have e (i : V) : term (boundary c) s i = ∑ j, f i j := by
    by_cases h : i ∈ s <;> simp [term,h,f,boundary]
  have swap (i j : V) : f i j = f j i := by
    by_cases a : i ∈ s
    · simp [f,term,a]
    by_cases b : j ∈ s
    · simp [f,term,b]
    by_cases t : i = j
    · rw [t]
    simp [f,term,a,b,t,Ne.symm t,Finset.insert_comm j i]
  let rank := Fintype.equivFin V
  have decomp (i j : V) : f i j = (if rank i < rank j then f i j else 0) +
      (if rank j < rank i then f j i else 0) := by
    rcases lt_trichotomy (rank i) (rank j) with h|h|h
    · simp [h,not_lt.mpr h.le]
    · have eq := rank.injective h; subst j; simp [f,term]
    · simp [h,not_lt.mpr h.le,swap j i]
  change (∑ i, term (boundary c) s i) = 0
  simp only [e]
  calc
    _ = ∑ i, ∑ j, ((if rank i < rank j then f i j else 0) + (if rank j < rank i then f j i else 0)) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => decomp i j
    _ = 0 := by
      simp only [Finset.sum_add_distrib]
      rw [Finset.sum_comm (f:=fun i j => if rank j < rank i then f j i else 0),twice]

omit [Fintype V] in
theorem coneSize (a : V) (c : Chain V) {r : ℕ} (h : pureSize r c) :
    pureSize (r+1) (cone a c) := by
  intro s hs
  by_cases e : a ∈ s
  · simp only [cone,ite_eq_left e] at hs
    rw [← h _ hs,Finset.card_erase_add_one e]
  · simp [cone,e] at hs

theorem contract (a : V) (c : Chain V) :
    boundary (cone a c) + cone a (boundary c) = c := by
  funext s
  change (∑ v, term (cone a c) s v) + cone a (boundary c) s = c s
  by_cases h : a ∈ s
  · have e (v : V) : term (cone a c) s v + term c (s.erase a) v =
        if v = a then c s else 0 := by
      by_cases p : v = a
      · subst v; simp [term,h,Finset.insert_erase h]
      by_cases u : v ∈ s
      · simp [term,u,p]
      have eq : (insert v s).erase a = insert v (s.erase a) := by
        ext x
        simp only [Finset.mem_erase,Finset.mem_insert]
        by_cases e : x = v <;> simp [e,p]
      simp [term,u,p,h,cone,eq,twice]
    rw [cone,ite_eq_left h,boundary,← Finset.sum_add_distrib]
    simp [e]
  · rw [cone,ite_eq_right h,add_zero,Finset.sum_eq_single a]
    · simp [term,h,cone]
    · intro v _ ne
      simp [term,cone,h,Ne.symm ne]
    · simp

theorem fill (a : V) (c : Chain V) (h : boundary c = 0) : boundary (cone a c) = c := by
  have e := contract a c
  rw [h,show cone a (0 : Chain V) = 0 by funext s; simp [cone],add_zero] at e
  exact e

end
end DeepThought.PhaseChain
