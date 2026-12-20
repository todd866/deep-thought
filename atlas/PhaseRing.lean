import PhaseSwitch
namespace DeepThought.PhaseRing
open Equiv DeepThought.PhaseSwitch
variable {X : Type} [DecidableEq X]

/-- The second phase of a cell is the first phase of the next. -/
def linked : List (Cell X) → Bool → Bool → Prop
  | [], a, b => a = b
  | c :: cs, a, b => c.2.1 = a ∧ linked cs c.2.2 b

def routes (w : List (Wire X)) (a b : Bool) (p : Perm X) :=
  ∃ cs : List (Cell X), cs.map Prod.fst = w ∧ linked cs a b ∧ run cs = p

theorem thread (cs : List (Cell X)) (a : Bool) :
    ∃ b, routes (cs.map Prod.fst) a b (run cs) := by
  induction cs generalizing a with
  | nil => exact ⟨a,[],rfl,rfl,rfl⟩
  | cons c cs ih =>
    let d := if c.2.1 = a then c else shift c
    have left : d.2.1 = a := by
      simp only [d,shift]
      cases e : c.2.1 <;> cases a <;> simp [e]
    have same : gate d = gate c := by unfold d; split; rfl; exact gauge c
    have wire : d.1 = c.1 := by unfold d; split <;> rfl
    obtain ⟨b,ds,h,l,r⟩ := ih d.2.2
    exact ⟨b,d::ds,by simp [wire,h],⟨left,l⟩,by simp [run,r,same]⟩

def fires (c : Cell X) : Bool := c.2.1 != c.2.2

omit [DecidableEq X] in
theorem fillGap (u v : List (Cell X)) (gap : Wire X) (a b : Bool) :
    ∃ l r middle, linked (l ++ (gap,middle) :: r) a b ∧
      l.map Prod.fst = u.map Prod.fst ∧ r.map Prod.fst = v.map Prod.fst ∧
      l.map fires = u.map fires ∧ r.map fires = v.map fires := by
  have back (w : List (Cell X)) :
      ∃ r z, linked r z b ∧ r.map Prod.fst = w.map Prod.fst ∧
        r.map fires = w.map fires := by
    induction w with
    | nil => exact ⟨[],b,rfl,rfl,rfl⟩
    | cons c w ih =>
      obtain ⟨r,z,h,hw,hf⟩ := ih
      refine ⟨(c.1,xor (fires c) z,z)::r,_,⟨rfl,h⟩,by simp [hw],?_⟩
      simp only [List.map_cons,hf]
      congr 1
      change (xor (fires c) z != z) = fires c
      cases fires c <;> cases z <;> decide
  induction u generalizing a with
  | nil =>
    obtain ⟨r,z,h,hw,hf⟩ := back v
    exact ⟨[],r,(a,z),⟨rfl,h⟩,rfl,hw,rfl,hf⟩
  | cons c u ih =>
    obtain ⟨l,r,m,h,hl,hr,hf,hg⟩ := ih (xor a (fires c))
    refine ⟨(c.1,a,xor a (fires c))::l,r,m,⟨rfl,h⟩,by simp [hl],hr,?_,hg⟩
    simp only [List.map_cons,hf]
    congr 1
    change (a != xor a (fires c)) = fires c
    cases fires c <;> cases a <;> decide

variable [Fintype X]

def parity (a b : Bool) : ℤˣ := if a = b then 1 else -1

theorem endpoint {cs : List (Cell X)} {a b : Bool}
    (h : linked cs a b) (proper : ∀ c ∈ cs, c.1.1 ≠ c.1.2) :
    Perm.sign (run cs) = parity a b := by
  induction cs generalizing a with
  | nil => change a = b at h; simp [h,run,parity]
  | cons c cs ih =>
    obtain ⟨rfl,tail⟩ := h
    have ne := proper c (by simp)
    rw [run,Perm.sign_mul,ih tail (fun d hd => proper d (by simp [hd]))]
    rcases c with ⟨⟨x,y⟩,s,t⟩
    change x ≠ y at ne
    cases s <;> cases t <;> cases b <;> simp [gate,parity,Perm.sign_swap ne]

theorem exactRoutes (w : List (Wire X)) (ok : ∀ u ∈ w, u.1 ≠ u.2)
    (a b : Bool) (p : Perm X) :
    routes w a b p ↔ Realizes w p ∧ Perm.sign p = parity a b := by
  have sound (z : Bool) (hz : routes w a z p) : Perm.sign p = parity a z := by
    obtain ⟨cs,rfl,h,rfl⟩ := hz
    exact endpoint h (fun c hc => ok c.1 (List.mem_map_of_mem hc))
  constructor
  · intro h
    refine ⟨?_,sound b h⟩
    obtain ⟨cs,hc,_,r⟩ := h
    exact ⟨cs,hc,r⟩
  · rintro ⟨⟨cs,rfl,rfl⟩,hs⟩
    obtain ⟨z,hz⟩ := thread cs a
    have e := (sound z hz).symm.trans hs
    have eq : z = b := by revert e; cases a <;> cases z <;> cases b <;> decide
    exact eq ▸ hz

theorem universalChain :
    ∃ w : List (Wire X), 2 * w.length = Fintype.card X * (Fintype.card X - 1) ∧
      ∀ (a b : Bool) (p : Perm X), routes w a b p ↔ Perm.sign p = parity a b := by
  obtain ⟨w,len,ok,h⟩ := properFabric (Finset.univ : Finset X)
  refine ⟨w,len,fun a b p => ?_⟩
  rw [exactRoutes w ok, and_iff_right (h p (by simp))]

omit [DecidableEq X] [Fintype X] in
theorem closeLink {cs : List (Cell X)} {a b : Bool} (h : linked cs a b)
    (x : X) (z : Bool) : linked (cs ++ [((x,x),b,z)]) a z := by
  induction cs generalizing a with
  | nil => change a = b at h; exact ⟨h.symm,rfl⟩
  | cons c cs ih => exact ⟨h.1,ih h.2⟩

omit [Fintype X] in
/-- A single comparison with no effect on the data can absorb the mismatch. -/
theorem bypass (x : X) (a : Bool) {p : Perm X} {w : List (Wire X)}
    (r : Realizes w p) : routes (w ++ [(x,x)]) a a p := by
  obtain ⟨cs,rfl,rfl⟩ := r
  obtain ⟨b,ds,hw,h,hr⟩ := thread cs a
  refine ⟨ds ++ [((x,x),b,a)],by simp [hw],closeLink h x a,?_⟩
  rw [PhaseSwitch.append,hr]
  have one : gate ((x,x),b,a) = 1 := by
    unfold gate
    split
    · rfl
    · exact swap_self x
  simp only [run,one,one_mul]

end DeepThought.PhaseRing
