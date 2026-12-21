import ControlBudget
import ControlBranches
namespace DeepThought.ControlBorders
open DeepThought.ControlBudget

def Border (x : Tape) (P b : Nat) :=
  b ≤ P ∧ ∀ i, i < b → x i = x (P-b+i)

-- Two suffix copies are nested inside the longer one.
theorem shift {x : Tape} {P b d : Nat} (u : Border x P b)
    (v : Border x P d) (le : d ≤ b) (i : Nat) (hi : i < d) :
    x i = x (b-d+i) := by
  rw [v.2 i hi,u.2 (b-d+i) (by omega)]
  have := u.1
  rw [show P-b+(b-d+i) = P-d+i by omega]

private theorem lastBorder (x : Tape) (P B : Nat) :
    ∃ b, b ≤ B ∧ Border x P b ∧ ∀ d, d ≤ B → Border x P d → d ≤ b := by
  induction B with
  | zero => exact ⟨0,by omega,⟨by omega,fun i hi => by omega⟩,fun _ h _ => h⟩
  | succ B ih =>
    by_cases e : Border x P (B+1)
    · exact ⟨B+1,by omega,e,fun _ h _ => h⟩
    obtain ⟨b,h,u,v⟩ := ih
    refine ⟨b,by omega,u,fun d hd w => v d ?_ w⟩
    by_cases r : d = B+1
    · exact False.elim (e (r ▸ w))
    omega

theorem overlap {x : Tape} {P b d e k : Nat} (u : Border x P b)
    (v : Border x P d) (w : Border x P e) (wide : b ≤ d+e)
    (hd : d+k ≤ b) (he : e+k ≤ b) : Next x d k = Next x e k := by
  funext i
  let j := d+e+i.val-b
  have h := shift u w (by omega) j (by unfold j; omega)
  have g := shift u v (by omega) j (by unfold j; omega)
  rw [show b-e+j = d+i.val by unfold j; omega] at h
  rw [show b-d+j = e+i.val by unfold j; omega] at g
  exact h.symm.trans g

-- A short internal period reduces all windows lying inside the prefix.
theorem shortPeriod {x : Tape} {P b d k : Nat} (u : Border x P b)
    (v : Border x P d) (lt : d < b) (s : b < d+k) (a : Nat)
    (fits : a+k ≤ b) : ∃ j, j < k ∧ Next x j k = Next x a k := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases h : a < k
    · exact ⟨a,h,rfl⟩
    let c := a-(b-d)
    obtain ⟨j,hj,e⟩ := ih c (by unfold c; omega) (by unfold c; omega)
    refine ⟨j,hj,e.trans ?_⟩
    funext i
    have t := shift u v (by omega) (c+i.val) (by unfold c; omega)
    rw [show b-d+(c+i.val) = a+i.val by unfold c; omega] at t
    exact t

def Covers (x : Tape) (P B k : Nat) (xs : List (Word k)) :=
  ∀ d, d < B → Border x P d → Next x d k ∈ xs

private theorem edge {x : Tape} {P b d k : Nat} (u : Border x P b)
    (v : Border x P d) (lt : d < b) (s : b < d+k) :
    ∃ xs : List (Word k), xs.length ≤ 2*k ∧
      ∀ a, a ≤ b → Next x a k ∈ xs := by
  refine ⟨(List.range k).map (fun j => Next x j k) ++
    (List.range k).map (fun j => Next x (b-j) k),by simp; omega,?_⟩
  intro a ha
  rw [List.mem_append]
  by_cases h : a+k ≤ b
  · obtain ⟨j,hj,e⟩ := shortPeriod u v lt s a h
    exact Or.inl (List.mem_map.mpr ⟨j,List.mem_range.mpr hj,e⟩)
  · exact Or.inr (List.mem_map.mpr ⟨b-a,List.mem_range.mpr (by omega),by
      simp [show b-(b-a) = a by omega]⟩)

theorem compress (x : Tape) (P k l : Nat) :
    ∃ xs : List (Word k), xs.length ≤ 2*k+2*l ∧ Covers x P (2^l*(2*k)) k xs := by
  induction l with
  | zero =>
    refine ⟨(List.range (2*k)).map (fun j => Next x j k),by simp,?_⟩
    intro d hd _
    exact List.mem_map.mpr ⟨d,List.mem_range.mpr (by simpa using hd),rfl⟩
  | succ l ih =>
    let B := 2^l*(2*k)
    rw [Nat.pow_succ,Nat.mul_comm (2^l) 2,Nat.mul_assoc]
    obtain ⟨b,bound,u,mx⟩ := lastBorder x P (2*B-1)
    have top (d : Nat) (hd : d < 2*B) (v : Border x P d) : d ≤ b :=
      mx d (by omega) v
    by_cases close : ∃ d, Border x P d ∧ d < b ∧ b < d+k
    · obtain ⟨d,v,lt,s⟩ := close
      obtain ⟨ys,len,h⟩ := edge u v lt s
      exact ⟨ys,by omega,fun a ha w => h _ (top a ha w)⟩
    obtain ⟨xs,len,c⟩ := ih
    have inside (d : Nat) (hd : d < b) (v : Border x P d) : d+k ≤ b :=
      Nat.le_of_not_lt (fun e => close ⟨d,v,hd,e⟩)
    by_cases more : ∃ d, B ≤ d ∧ d < b ∧ Border x P d
    · obtain ⟨e,lo,lt,w⟩ := more
      refine ⟨Next x b k :: Next x e k :: xs,by simp; omega,?_⟩
      intro d hd v
      have z := top d hd v
      simp only [List.mem_cons]
      by_cases low : d < B
      · exact .inr (.inr (c d low v))
      by_cases eq : d = b
      · exact .inl (by rw [eq])
      have ab : b < 2*B := by omega
      exact .inr (.inl (overlap u v w (by omega) (inside d (by omega) v) (inside e lt w)))
    · refine ⟨Next x b k :: xs,by simp; omega,?_⟩
      intro d hd v
      have z := top d hd v
      by_cases low : d < B
      · exact List.mem_cons.mpr (.inr (c d low v))
      have eq : d = b := by
        apply Classical.byContradiction; intro ne
        exact more ⟨d,by omega,by omega,v⟩
      simp [eq]

theorem witnessed {P k : Nat} (x h : Tape) (same : First h P = First x P)
    (bd : Bounded h P) (small : 2*k ≤ P) :
    ∃ d, d < P-P/2 ∧ Border x P d ∧ Next h P k = Next x d k := by
  obtain ⟨q,lo,hi,rep⟩ := upperHalf h P bd
  have eq (i : Nat) (lt : i < P) : h i = x i := congrFun same ⟨i,lt⟩
  have jump (i : Nat) : h (q+i) = h i := by
    calc
      _ = h ((q+i)%q) := rep _
      _ = h i := by rw [Nat.add_comm q i,Nat.add_mod_right,← rep i]
  refine ⟨P-q,by omega,⟨by omega,?_⟩,?_⟩
  · intro i lt
    rw [show P-(P-q) = q by omega,← eq i (by omega),← eq (q+i) (by omega),jump]
  · funext j
    unfold Next
    rw [show P+j.val = q+(P-q+j.val) by omega,jump,eq _ (by omega)]

theorem feedback (P k l : Nat) (small : 2*k ≤ P) (depth : P-P/2 ≤ 2^l*(2*k))
    (room : (2*k+2*l)*(2*k+2*l) + 2 < 2*2^k + (2*k+2*l)) (u : Word P) :
    ∃ a : Word k, ∀ h t : Tape, Bounded h P → Bounded t P →
      First h P = u → First t P = u → Next h P k ≠ add (Next t P k) a := by
  let x : Tape := fun i => if e : i < P then u ⟨i,e⟩ else false
  have ex : First x P = u := by funext i; simp [First,x]
  obtain ⟨xs,len,c⟩ := compress x P k l
  have mem (h : Tape) (bd : Bounded h P) (eq : First h P = u) : Next h P k ∈ xs := by
    obtain ⟨d,hd,v,e⟩ := witnessed x h (eq.trans ex.symm) bd small
    rw [e]; exact c d (by omega) v
  have bound : xs.length * xs.length + 2 < 2*2^k + xs.length := by
    have g := Nat.mul_le_mul (show xs.length-1 ≤ 2*k+2*l-1 by omega) len
    rw [Nat.sub_mul,Nat.sub_mul,Nat.one_mul,Nat.one_mul] at g
    have h := Nat.le_mul_self (2*k+2*l)
    omega
  obtain ⟨a,s⟩ := separate xs bound
  exact ⟨a,fun h t bh bt eh et => s _ (mem h bh eh) _ (mem t bt et)⟩

theorem growth (s : Nat) (hs : 2 ≤ s) : 2*s+8 ≤ 2^(s+2) := by
  induction s with
  | zero => omega
  | succ s ih =>
    by_cases e : s = 1
    · subst s; decide
    have := ih (by omega)
    rw [Nat.pow_succ]; omega

open DeepThought.ControlBranches DeepThought.ControlReplay

theorem scaleLower (s P : Nat) (hs : 2 ≤ s) (lo : 2^(2^(s+1)) ≤ P) (p : Policy) :
    ∃ h t, Bounded h P ∧ Bounded t P ∧
      ∀ j, j < P+s → run (fun _ => false) p h j = run (fun _ => true) p t j := by
  have a := Nat.lt_two_pow_self (n:=s)
  have b := Nat.lt_two_pow_self (n:=2^s)
  have r := closed s (2^s)
  rw [Nat.pow_succ,Nat.mul_two,Nat.pow_add] at lo
  have h := Nat.mul_le_mul_left (2^(2^s)) (show s ≤ 2^(2^s) by omega)
  apply adaptiveCollision P s (by omega) (by omega) (by omega) p

theorem scaleUpper (s P : Nat) (hs : 2 ≤ s) (lo : 2^(2^(s+1)) ≤ P)
    (hi : P ≤ 2^(2^(s+2))) (u : Word P) :
    ∃ a : Word (2*s+8), ∀ h t : Tape, Bounded h P → Bounded t P →
      First h P = u → First t P = u → Next h P (2*s+8) ≠ add (Next t P (2*s+8)) a := by
  have g := growth s hs
  have b := Nat.lt_two_pow_self (n:=2^s)
  have c : 2^3 ≤ 2^(2^s) := Nat.pow_le_pow_right (by decide) (by have := Nat.lt_two_pow_self (n:=s); omega)
  have a := Nat.lt_two_pow_self (n:=s)
  rw [Nat.pow_succ,Nat.mul_two,Nat.pow_add] at lo
  have w := Nat.mul_le_mul_left (2^(2^s)) (show 8 ≤ 2^(2^s) by omega)
  apply feedback P (2*s+8) (2^(s+2))
  · rw [Nat.pow_succ,Nat.pow_succ] at g
    omega
  · have d := Nat.mul_le_mul_left (2^(2^(s+2))) (show 1 ≤ 2*(2*s+8) by omega)
    omega
  · let R := 2*(2*s+8)+2*2^(s+2)
    have le : R ≤ 2^((s+2)+2) := by
      rw [Nat.pow_add _ (s+2) 2]; unfold R; omega
    have sq := Nat.mul_le_mul le le
    rw [← Nat.pow_add,show s+2+2+(s+2+2) = 2*s+8 by omega] at sq
    unfold R at sq
    omega
end DeepThought.ControlBorders
