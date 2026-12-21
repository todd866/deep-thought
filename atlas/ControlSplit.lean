import ControlBorders
namespace DeepThought.ControlSplit
open DeepThought.ControlBudget DeepThought.ControlBorders

theorem rectangular {k : Nat} (xs ys : List (Word k))
    (room : xs.length * ys.length < 2^k) :
    ∃ a : Word k, ∀ x ∈ xs, ∀ y ∈ ys, x ≠ add y a := by
  let bad := xs.flatMap (fun x => ys.map (add x))
  have len : bad.length = xs.length * ys.length := by
    simp only [bad,List.length_flatMap,List.length_map,List.map_const',List.sum_replicate_nat]
  have miss : ∃ a : Word k, a ∉ bad := by
    apply Classical.byContradiction
    intro neg
    have sub : words k ⊆ bad := fun {_} _ => Classical.byContradiction fun e => neg ⟨_,e⟩
    have h := (countWords k).2.length_le_of_subset sub
    rw [(countWords k).1,len] at h
    omega
  obtain ⟨a,ha⟩ := miss
  refine ⟨a,fun x hx y hy e => ha (List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,?_⟩⟩)⟩
  rw [e]; funext i; unfold add; cases y i <;> cases a i <;> rfl

def Options (x : Tape) (P k : Nat) (xs : List (Word k)) :=
  ∀ h, Bounded h P → First h P = First x P → Next h P k ∈ xs

theorem ordinary (x : Tape) (P k l : Nat) (small : 2*k ≤ P)
    (depth : P-P/2 ≤ 2^l*(2*k)) :
    ∃ xs, xs.length ≤ 2*k+2*l ∧ Options x P k xs := by
  obtain ⟨xs,len,c⟩ := compress x P k l
  refine ⟨xs,len,fun h bd eq => ?_⟩
  obtain ⟨d,hd,u,e⟩ := witnessed x h eq bd small
  rw [e]; exact c d (by omega) u

def Short (x : Tape) (P Q : Nat) :=
  ∃ h, Bounded h Q ∧ First h P = First x P

theorem reduced (x : Tape) (P Q k : Nat) (cut : ¬ Short x P Q) :
    ∃ xs, xs.length ≤ P-Q ∧ Options x P k xs := by
  refine ⟨(List.range (P-Q)).map (fun r j => x ((P+j.val)%(Q+r+1))),by simp,?_⟩
  intro h bd eq
  obtain ⟨p,hp,le,rep⟩ := bd
  have high : Q < p := Nat.lt_of_not_ge fun lo => cut ⟨h,⟨p,hp,lo,rep⟩,eq⟩
  refine List.mem_map.mpr ⟨p-Q-1,List.mem_range.mpr (by omega),?_⟩
  funext j
  have lt := Nat.mod_lt (P+j.val) hp
  have e : h ((P+j.val)%p) = x ((P+j.val)%p) := congrFun eq ⟨_,by omega⟩
  simp only [show Q+(p-Q-1)+1 = p by omega,Next,← e,← rep (P+j.val)]

private theorem blocks {P Q r : Nat} {h x : Tape} (sum : P = Q+r)
    (eq : First h P = First x P) :
    First h Q = First x Q ∧ Next h Q r = Next x Q r :=
  ⟨funext fun i => congrFun eq ⟨i.val,by omega⟩,
   funext fun i => congrFun eq ⟨Q+i.val,by omega⟩⟩

def Strategy (P Q r k : Nat) :=
  ∀ u : Word Q, ∃ a : Word r, ∀ x y : Tape,
    First x Q = u → First y Q = u → Next x Q r = add (Next y Q r) a →
    ∃ b : Word k, ∀ h t : Tape, Bounded h P → Bounded t P →
      First h P = First x P → First t P = First y P → Next h P k ≠ add (Next t P k) b

theorem split (P Q r k l d : Nat) (sum : P = Q+r)
    (early : 2*r ≤ Q) (ed : Q-Q/2 ≤ 2^d*(2*r))
    (er : (2*r+2*d)*(2*r+2*d)+2 < 2*2^r+(2*r+2*d))
    (small : 2*k ≤ P) (depth : P-P/2 ≤ 2^l*(2*k))
    (room : r*(2*k+2*l) < 2^k) : Strategy P Q r k := by
  intro u
  obtain ⟨a,g⟩ := feedback Q r d early ed er u
  refine ⟨a,fun x y ex ey out => ?_⟩
  have sparse : ¬ Short x P Q ∨ ¬ Short y P Q := by
    by_cases hx : Short x P Q
    · right; intro hy
      obtain ⟨h,bh,ph⟩ := hx
      obtain ⟨t,bt,pt⟩ := hy
      obtain ⟨i,j⟩ := blocks sum ph
      obtain ⟨v,w⟩ := blocks sum pt
      exact g h t bh bt (i.trans ex) (v.trans ey) (by rw [j,w,out])
    · exact Or.inl hx
  have cover : ∃ xs ys, Options x P k xs ∧ Options y P k ys ∧ xs.length*ys.length < 2^k := by
    rcases sparse with hx | hy
    · obtain ⟨xs,m,c⟩ := reduced x P Q k hx
      obtain ⟨ys,n,e⟩ := ordinary y P k l small depth
      exact ⟨xs,ys,c,e,Nat.lt_of_le_of_lt (Nat.mul_le_mul (by omega) n) room⟩
    · obtain ⟨xs,m,c⟩ := ordinary x P k l small depth
      obtain ⟨ys,n,e⟩ := reduced y P Q k hy
      rw [Nat.mul_comm] at room
      exact ⟨xs,ys,c,e,Nat.lt_of_le_of_lt (Nat.mul_le_mul m (by omega)) room⟩
  obtain ⟨xs,ys,c,e,lt⟩ := cover
  obtain ⟨b,hb⟩ := rectangular xs ys lt
  exact ⟨b,fun h t bh bt ph pt => hb _ (c h bh ph) _ (e t bt pt)⟩

-- Two fixed internal maps. Each consumes only an already observed finite word.
def Wired (P Q r k : Nat) :=
  ∃ f : Word Q → Word r, ∃ g : Word P → Word k,
    ∀ h t : Tape, Bounded h P → Bounded t P →
      First h Q = First t Q →
      Next h Q r = add (Next t Q r) (f (First h Q)) →
      Next h P k ≠ add (Next t P k) (g (First h P))

theorem internal {P Q r k : Nat} (sum : P = Q+r) (s : Strategy P Q r k) :
    Wired P Q r k := by
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice s
  let possible := fun (z : Word P) (h t : Tape) => First h P = z ∧
    First h Q = First t Q ∧ Next h Q r = add (Next t Q r) (f (First h Q))
  have choose (z : Word P) : ∃ b : Word k, ∀ h t, possible z h t → Bounded h P →
      Bounded t P → Next h P k ≠ add (Next t P k) b := by
    by_cases e : ∃ x y, possible z x y
    · obtain ⟨x,y,px,eq,out⟩ := e
      obtain ⟨b,hb⟩ := hf (First x Q) x y rfl eq.symm out
      refine ⟨b,fun h t hh bh bt => ?_⟩
      obtain ⟨ph,eh,oh⟩ := hh
      have matchX := ph.trans px.symm
      obtain ⟨u,v⟩ := blocks sum matchX
      rw [u,v,out] at oh
      have w : Next t Q r = Next y Q r := by
        funext j
        have a := congrFun oh j
        unfold add at a
        revert a
        cases Next t Q r j <;> cases Next y Q r j <;> cases f (First x Q) j <;> decide
      apply hb _ _ bh bt matchX
      funext j
      by_cases low : j.val < Q
      · exact congrFun (eh.symm.trans (u.trans eq)) ⟨j.val,low⟩
      · have a := congrFun w ⟨j.val-Q,by omega⟩
        simpa only [First,Next,Nat.add_sub_of_le (show Q ≤ j.val by omega)] using a
    · exact ⟨fun _ => false,fun h t a => (e ⟨h,t,a⟩).elim⟩
  obtain ⟨g,hg⟩ := Classical.axiomOfChoice choose
  exact ⟨f,g,fun h t bh bt e o => hg _ h t ⟨rfl,e,o⟩ bh bt⟩

theorem thousand : Wired 1000 991 9 8 :=
  internal (by decide) (split 1000 991 9 8 5 5 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide))

theorem leading (s e P : Nat) (hs : 2 ≤ s) (he : e ≤ s+3) (ceil : 2*s+8 ≤ 2^e)
    (lo : 2^(2^(s+1)) ≤ P) (hi : P ≤ 2^(2^(s+2))) :
    Wired P (P-(2*s+8)) (2*s+8) (s+e+5) := by
  let r := 2*s+8
  let l := 2^(s+2)
  have g : r ≤ l := growth s hs
  have a := Nat.lt_two_pow_self (n:=s)
  have c : 2^4 ≤ 2^(2^s) := Nat.pow_le_pow_right (by decide)
    (by exact Nat.pow_le_pow_right (n:=2) (by decide) hs)
  have w := Nat.mul_le_mul_left (2^(2^s)) (show 12 ≤ 2^(2^s) by omega)
  rw [Nat.pow_succ,Nat.mul_two,Nat.pow_add] at lo
  have enough : 3*r ≤ P := by
    have := Nat.lt_two_pow_self (n:=2^s)
    have z : l = 2^s*4 := by unfold l; rw [Nat.pow_add]
    omega
  have limit : 2*r+2*l ≤ 2^(s+4) := by
    have z : 2^(s+4) = l*4 := by unfold l; rw [Nat.pow_add _ (s+2) 2]
    omega
  have cap (j : Nat) (hj : 0 < j) : P ≤ 2^l*(2*j) := by
    have m := Nat.mul_le_mul_left (2^l) (show 1 ≤ 2*j by omega)
    exact Nat.le_trans hi (by simpa using m)
  change Wired P (P-r) r (s+e+5)
  apply internal (by omega)
  apply split P (P-r) r (s+e+5) l l (by omega) (by omega)
  · have := cap r (by unfold r; omega); omega
  · have sq := Nat.mul_le_mul limit limit
    rw [← Nat.pow_add,show s+4+(s+4) = r by unfold r; omega] at sq
    have : 2 ≤ r := by unfold r; omega
    omega
  · unfold r at enough; omega
  · have := cap (s+e+5) (by omega); omega
  · have h : 2*(s+e+5)+2*l ≤ 2^(s+4) := by unfold r at limit; omega
    have m := Nat.mul_le_mul ceil h
    rw [← Nat.pow_add,show e+(s+4) = s+e+4 by omega] at m
    rw [Nat.pow_succ]
    have := Nat.pow_pos (a:=2) (n:=s+e+4) (by omega)
    unfold r
    omega
end DeepThought.ControlSplit
