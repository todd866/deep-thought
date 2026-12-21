import SlipTrim
namespace DeepThought.SlipMarker
open SlipTransit SlipTrim
noncomputable section

-- The integer track avoids a reset or wrap during an unbounded experiment.
structure Track where
  len : ℤ → ℕ
  bounds : ∀ i, 2 ≤ len i ∧ len i ≤ 4

abbrev Pos (L : Track) := {z : ℤ × ℕ // z.2 < L.len z.1}
variable (L : Track)

def start (i : ℤ) : Pos L := ⟨(i,0),by have := L.bounds i; simp; omega⟩

def succ (z : Pos L) : Pos L :=
  if h : z.val.2+1 < L.len z.val.1 then ⟨(z.val.1,z.val.2+1),h⟩
  else start L (z.val.1+1)

def prev (z : Pos L) : Pos L :=
  if h : z.val.2 = 0 then
    ⟨(z.val.1-1,L.len (z.val.1-1)-1),by
      have := L.bounds (z.val.1-1); simp; omega⟩
  else ⟨(z.val.1,z.val.2-1),by have := z.property; simp; omega⟩

def move : Equiv.Perm (Pos L) where
  toFun := succ L
  invFun := prev L
  left_inv := by
    rintro ⟨⟨i,j⟩,h⟩
    change j < L.len i at h
    apply Subtype.ext
    simp only [prev,succ,start]
    split_ifs <;> simp_all <;> omega
  right_inv := by
    rintro ⟨⟨i,j⟩,h⟩
    change j < L.len i at h
    have := L.bounds (i-1)
    apply Subtype.ext
    by_cases e : j=0
    · subst j
      simp only [prev,dite_true,succ]
      rw [dite_eq_right (by omega)]
      simp [start]
    · simp only [prev,dite_eq_right e,succ]
      rw [dite_eq_left (by omega)]
      simp; omega

def walk (t : ℕ) := (move L)^[t] (start L 0)

theorem once : Function.Injective (walk L) := by
  let rank := fun z : Pos L => 4*z.val.1 + (z.val.2:ℤ)
  have h : StrictMono (fun t => rank (walk L t)) := by
    apply strictMono_nat_of_lt_succ
    intro t
    have e : walk L (t+1) = succ L (walk L t) := Function.iterate_succ_apply' _ _ _
    change rank (walk L t) < rank (walk L (t+1))
    rw [e]
    have b := (walk L t).property
    have a := L.bounds (walk L t).val.1
    unfold rank succ
    split <;> simp [start] <;> omega
  intro i j eq
  exact h.injective (congrArg rank eq)

theorem inside (i t s : ℕ) (h : walk L t = start L i) (hs : s < L.len i) :
    (walk L (t+s)).val = ((i:ℤ),s) := by
  induction s with
  | zero => rw [Nat.add_zero,h]; rfl
  | succ s ih =>
    have a := ih (by omega)
    rw [← Nat.add_assoc,show walk L (t+s+1) = succ L (walk L (t+s)) from
      Function.iterate_succ_apply' _ _ _]
    unfold succ
    split
    · simp [a]
    · rename_i e; simp [a] at e; omega

theorem cross (i t : ℕ) (h : walk L t = start L i) :
    walk L (t+L.len i) = start L (i+1) := by
  have b := L.bounds i
  have a := inside L i t (L.len i-1) h (by omega)
  rw [show t+L.len i = t+(L.len i-1)+1 by omega,
      show walk L (t+(L.len i-1)+1) = succ L (walk L (t+(L.len i-1))) from
        Function.iterate_succ_apply' _ _ _]
  unfold succ
  split
  · rename_i e; simp [a] at e; omega
  · simp [a]
variable (g : ℕ → ℕ) (d : ℕ)
def layout (n : ℕ) := g ((n+2)/3)

theorem legal (h : valid g) : valid (layout g) := by
  refine ⟨h.1,?_⟩
  intro i
  unfold layout
  by_cases e : (i+1+2)/3 = (i+2)/3
  · exact Or.inl (congrArg g e)
  rw [show (i+1+2)/3 = (i+2)/3+1 by omega]
  exact h.2 _

def rail : Track where
  len i := if g (i.toNat+1) = g i.toNat then 3 else if d=0 then 4 else 2
  bounds i := by split_ifs <;> omega

def due (n : ℕ) := arrival (layout g) d n - 1

def slot (n : ℕ) :=
  if n%3=0 then 0 else (rail g d).len (n/3 : ℕ) - (3-n%3)

theorem at_block (h : valid g) (i : ℕ) :
    walk (rail g d) (due g d (3*i)) = start (rail g d) i := by
  induction i with
  | zero =>
    have e : due g d (3*0) = 0 := by simp [due,arrival,layout,h.1]
    rw [e]; rfl
  | succ i ih =>
    have e : due g d (3*(i+1)) = due g d (3*i) + (rail g d).len i := by
      have b := bound g h i
      have a := h.2 i
      simp only [due,arrival,layout,rail,Int.toNat_natCast,
        show (3*i+2)/3=i by omega,show (3*(i+1)+2)/3=i+1 by omega]
      split_ifs <;> omega
    rw [e,Nat.cast_succ]
    exact cross _ i _ ih

theorem at_site (h : valid g) (n : ℕ) :
    (walk (rail g d) (due g d n)).val = (↑(n/3 : ℕ),slot g d n) := by
  let i := n/3
  have eq : n = 3*i+n%3 := by omega
  have b := bound g h i
  have a := h.2 i
  have E : due g d n = due g d (3*i) + slot g d n := by
    have q : (n+2)/3 = if n%3=0 then i else i+1 := by split <;> omega
    simp only [due,arrival,layout,slot,rail,Int.toNat_natCast,q,show (3*i+2)/3=i by omega]
    change _ = _ + (if n%3=0 then 0 else (if g (i+1)=g i then 3 else if d=0 then 4 else 2) - (3-n%3))
    split_ifs <;> omega
  have lt : slot g d n < (rail g d).len i := by
    have := (rail g d).bounds i
    unfold slot
    change (if n%3=0 then 0 else (rail g d).len i - (3-n%3)) < _
    split <;> omega
  rw [E]
  exact inside _ i _ _ (at_block g d h i) lt

def fire (n : ℕ) (z : Pos (rail g d)) := z.val = (↑(n/3 : ℕ),slot g d n)

theorem cue (h : valid g) (n t : ℕ) :
    fire g d n (walk (rail g d) t) ↔ t = due g d n := by
  unfold fire
  rw [← at_site g d h n]
  exact ⟨fun e => once _ (Subtype.ext e),fun e => by rw [e]⟩
open scoped Classical

def controlled (n : ℕ) (u : PathR) (a : R) : PathR
  | 0 => a
  | t+1 =>
    let p := controlled n u a t
    (if fire g d n (walk (rail g d) t) then trim d p else p) +
      jump d (n+layout g n) u t

def cascade (u : PathR) (z : ℕ → R) : ℕ → PathR
  | 0 => u
  | n+1 => controlled g d n (cascade u z n) (z n)

theorem replaces (h : valid g) (u : PathR) (z : ℕ → R) (n : ℕ) :
    cascade g d u z n = relay (layout g) d u z n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cascade,relay,ih]
    funext t
    induction t with
    | zero => rfl
    | succ t e =>
      simp only [controlled,line,e,cue g d h,due]

theorem delivers (h : valid g) (hd : d ≤ 1) (u v : PathR)
    (src : SlipOdds.mark (u d) ≠ SlipOdds.mark (v d)) (z : ℕ → R) (n : ℕ) :
    let l := driven d (n+layout g n) (cascade g d u z n) (z n)
    let w := driven d (n+layout g n) (cascade g d v z n) (z n)
    quiet l w (due g d n+1) ∧ l (due g d n+1) ≠ w (due g d n+1) := by
  have e : due g d n+1 = arrival (layout g) d n := by unfold due arrival; split <;> omega
  rw [replaces g d h,replaces g d h,e]
  exact raw_end _ d (legal g h) hd u v src z n
end
end DeepThought.SlipMarker
