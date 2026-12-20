import Mathlib
namespace DeepThought.PhaseSwitch
open Equiv
variable {X : Type} [DecidableEq X]

abbrev Wire (X : Type) := X × X
abbrev Cell (X : Type) := Wire X × (Bool × Bool)

def gate (c : Cell X) : Perm X :=
  if c.2.1 = c.2.2 then 1 else swap c.1.1 c.1.2

def run : List (Cell X) → Perm X
  | [] => 1
  | c :: cs => run cs * gate c

theorem append (u v : List (Cell X)) : run (u ++ v) = run v * run u := by
  induction u <;> simp [run, *, mul_assoc]

def shift (c : Cell X) : Cell X := (c.1, !c.2.1, !c.2.2)

theorem gauge (c : Cell X) : gate (shift c) = gate c := by
  simp [gate, shift]

def Realizes (w : List (Wire X)) (p : Perm X) :=
  ∃ cs : List (Cell X), cs.map Prod.fst = w ∧ run cs = p

theorem chain {u v : List (Wire X)} {p q : Perm X}
    (a : Realizes u p) (b : Realizes v q) : Realizes (u ++ v) (q * p) := by
  obtain ⟨cs,rfl,rfl⟩ := a
  obtain ⟨ds,rfl,rfl⟩ := b
  exact ⟨cs ++ ds, List.map_append, append cs ds⟩

theorem idle (w : List (Wire X)) : Realizes w 1 := by
  induction w with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons a w ih =>
    obtain ⟨cs,h,k⟩ := ih
    exact ⟨(a,false,false)::cs, by simp [h], by simp [run,gate,k]⟩

theorem select {a : Wire X} {w : List (Wire X)} (ha : a ∈ w) :
    Realizes w (swap a.1 a.2) := by
  obtain ⟨u,v,rfl⟩ := List.append_of_mem ha
  have one : Realizes [a] (swap a.1 a.2) :=
    ⟨[(a,false,true)],rfl,by simp [run,gate]⟩
  simpa using chain (idle u) (chain one (idle v))

/-- Each row can park one label. Later rows do not touch that label. -/
theorem properFabric (s : Finset X) :
    ∃ w : List (Wire X), 2 * w.length = s.card * (s.card - 1) ∧
      (∀ a ∈ w, a.1 ≠ a.2) ∧
      ∀ p : Perm X, (∀ z ∉ s, p z = z) → Realizes w p := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨[],by simp,by simp,fun p h => ?_⟩
    have e : p = 1 := by ext z; exact h z (by simp)
    rw [e]
    exact idle _
  | @insert x s hx ih =>
    obtain ⟨w,len,proper,ih⟩ := ih
    let row := s.toList.map (fun y => (x,y))
    refine ⟨row ++ w, ?_, ?_, fun p hp => ?_⟩
    · simp only [List.length_append, row, List.length_map, Finset.length_toList,
        Finset.card_insert_of_notMem hx]
      cases h : s.card <;> rw [h] at len <;> simp at len ⊢ <;> first | assumption | nlinarith
    · intro a ha
      rcases List.mem_append.mp ha with h | h
      · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
        exact fun (e : x = b) => hx (e.symm ▸ Finset.mem_toList.mp hb)
      exact proper a h
    let y := p.symm x
    have py : p y = x := p.apply_symm_apply x
    have first : Realizes row (swap x y) := by
      by_cases eq : x = y
      · rw [← eq, swap_self]; exact idle _
      have hy : y ∈ s := by
        by_contra hn
        exact eq (py.symm.trans (hp y (by simp [Ne.symm eq,hn])))
      exact select (a := (x,y)) (by simp [row,hy])
    have tailPart : Realizes w (p * swap x y) := by
      apply ih
      intro z hz
      by_cases e : z = x
      · subst z; simp [py]
      have f : z ≠ y := by
        intro h
        have pz := hp z (by simp [e,hz])
        exact e (pz.symm.trans (h ▸ py : p z = x))
      rw [Perm.mul_apply, swap_apply_of_ne_of_ne e f]
      exact hp z (by simp [e,hz])
    simpa [mul_assoc] using chain first tailPart

theorem fabric (s : Finset X) :
    ∃ w : List (Wire X), 2 * w.length = s.card * (s.card - 1) ∧
      ∀ p : Perm X, (∀ z ∉ s, p z = z) → Realizes w p := by
  obtain ⟨w,len,_,h⟩ := properFabric s
  exact ⟨w,len,h⟩

theorem universal [Fintype X] :
    ∃ w : List (Wire X), 2 * w.length = Fintype.card X * (Fintype.card X - 1) ∧
      ∀ p : Perm X, Realizes w p := by
  obtain ⟨w,len,h⟩ := fabric (Finset.univ : Finset X)
  exact ⟨w,len,fun p => h p (by simp)⟩

/-- Every first phase can be prescribed independently of the desired program. -/
def mask (f : ℕ → Bool) : List (Cell X) → List (Cell X)
  | [] => []
  | c :: cs => (if c.2.1 = f 0 then c else shift c) :: mask (fun i => f (i+1)) cs

theorem hidden (cs : List (Cell X)) (f : ℕ → Bool) :
    (mask f cs).map (fun c => (c.1,c.2.1)) =
      cs.mapIdx (fun i c => (c.1,f i)) ∧ run (mask f cs) = run cs := by
  induction cs generalizing f with
  | nil => exact ⟨rfl,rfl⟩
  | cons c cs ih =>
    obtain ⟨wire,prog⟩ := ih (fun i => f (i+1))
    simp only [mask,List.map_cons,List.mapIdx_cons,run,wire,prog]
    split
    · simp_all
    · rename_i h
      have b : (!c.2.1) = f 0 := by revert h; cases c.2.1 <;> cases f 0 <;> decide
      simp [gauge,show (shift c).1 = c.1 from rfl,show (shift c).2.1 = f 0 from b]

/-- Prescribe the complete visible record before choosing the permutation. -/
theorem sameRecord [Fintype X] :
    ∃ w : List (Wire X), 2 * w.length = Fintype.card X * (Fintype.card X - 1) ∧
      ∀ (f : ℕ → Bool) (p : Perm X), ∃ cs : List (Cell X),
        cs.map (fun c => (c.1,c.2.1)) = w.mapIdx (fun i a => (a,f i)) ∧ run cs = p := by
  obtain ⟨w,len,h⟩ := universal (X := X)
  refine ⟨w,len,fun f p => ?_⟩
  obtain ⟨cs,hw,hp⟩ := h p
  refine ⟨mask f cs,?_,(hidden cs f).2.trans hp⟩
  rw [(hidden cs f).1, ← hw]
  clear hp hw
  induction cs generalizing f with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.mapIdx_cons,List.map_cons]
    exact congrArg (List.cons (c.1,f 0)) (ih (fun i => f (i+1)))

theorem orderMatters :
    let a : Cell (Fin 3) := ((0,1),false,true)
    let b : Cell (Fin 3) := ((1,2),false,true)
    run [a,b] 0 = 2 ∧ run [b,a] 0 = 1 := by decide

end DeepThought.PhaseSwitch
