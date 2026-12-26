import PulseEnds

/-! A reversible wire for each endpoint. Array index k is the position
after k+1 shifts. Position L is back at the sender on a loop of length L+1. -/
namespace DeepThought.PulseRelay
open ExchangePulse PulseWake PulseEcho PulseEnds
open scoped Classical
noncomputable section

abbrev Symbol := Trit × Trit
abbrev Packet := Option Symbol × Option Symbol
abbrev Bank (L : ℕ) := Fin (L+1) → Packet
def empty : Packet := (none,none)
def clean (L : ℕ) : Bank L := fun _ => empty
def pack (a : Symbol × Symbol) : Packet := (some a.1,some a.2)
def load (a : Symbol × Symbol) (x : Packet) : Packet :=
  (Equiv.swap none (some a.1) x.1, Equiv.swap none (some a.2) x.2)

theorem load_twice (a : Symbol × Symbol) (x : Packet) : load a (load a x) = x := by
  simp [load]

theorem load_empty (a : Symbol × Symbol) : load a empty = pack a := by
  simp [load,empty,pack]

variable {L : ℕ}

def roll (a : Symbol × Symbol) (w : Bank L) : Bank L := fun k =>
  if k.val = 0 then load a (w (Fin.last L)) else w ⟨k.val-1,by omega⟩

def unroll (a : Symbol × Symbol) (w : Bank L) : Bank L := fun k =>
  if h : k.val = L then load a (w 0) else w ⟨k.val+1,by omega⟩

theorem undo (a : Symbol × Symbol) (w : Bank L) : unroll a (roll a w) = w := by
  funext k
  by_cases e : k.val = L
  · have z : k = Fin.last L := Fin.ext e
    subst k
    simp [unroll,roll,load_twice]
  · simp [unroll,roll,e]

theorem redo (a : Symbol × Symbol) (w : Bank L) : roll a (unroll a w) = w := by
  funext k
  by_cases e : k.val = 0
  · have z : k = 0 := Fin.ext e
    subst k
    simp [unroll,roll,load_twice]
  · have ne : k.val-1 ≠ L := by omega
    simp [roll,unroll,e,ne, Nat.sub_add_cancel (show 1 ≤ k.val by omega)]

variable {V E : Type} {inc : V → E → Prop} {d : E → ℕ} {D : ℕ} (i j : E)
abbrev State (inc : V → E → Prop) (L : ℕ) := Pair inc × Bank L
def ends (x : Pair inc) : Symbol × Symbol := (probe i x,probe j x)

def relay (inc : V → E → Prop) (L : ℕ) : Equiv.Perm (State inc L) where
  toFun z := (dynamics inc z.1,roll (ends i j z.1) z.2)
  invFun z := ((dynamics inc).symm z.1,unroll (ends i j ((dynamics inc).symm z.1)) z.2)
  left_inv z := by simp [undo]
  right_inv z := by simp [redo]

variable (z : State inc L)

theorem relay_bank : (relay i j inc L z).2 = roll (ends i j z.1) z.2 := rfl

theorem source (n : ℕ) : ((relay i j inc L)^[n] z).1 = (dynamics inc)^[n] z.1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact congrArg (dynamics inc) ih

-- An unread slot has only moved. No assumptions about its original contents.
theorem before (n k : ℕ) (hk : k ≤ L) (hn : n ≤ k) :
    ((relay i j inc L)^[n] z).2 ⟨k,by omega⟩ = z.2 ⟨k-n,by omega⟩ := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    rw [relay_bank]
    rw [roll,ite_eq_right (show k ≠ 0 by omega),ih (k-1) (by omega) (by omega)]
    apply congrArg z.2
    apply Fin.ext
    dsimp
    omega

theorem travel_slot (t k : ℕ) (hk : k ≤ L) :
    ((relay i j inc L)^[t+(k+1)] z).2 ⟨k,by omega⟩ =
      load (ends i j ((dynamics inc)^[t] z.1))
        (((relay i j inc L)^[t] z).2 (Fin.last L)) := by
  induction k with
  | zero =>
    rw [Function.iterate_succ_apply']
    rw [relay_bank]
    rw [roll,ite_eq_left (show (0:ℕ) = 0 from rfl),source]
  | succ k ih =>
    rw [← Nat.add_assoc,Function.iterate_succ_apply']
    rw [relay_bank]
    rw [roll,ite_eq_right (show k+1 ≠ 0 by omega)]
    exact ih (by omega)

theorem first_pass (t k : ℕ) (ht : t ≤ L) (hk : k ≤ L) :
    ((relay i j inc L)^[t+(k+1)] z).2 ⟨k,by omega⟩ =
      load (ends i j ((dynamics inc)^[t] z.1)) (z.2 ⟨L-t,by omega⟩) := by
  rw [travel_slot i j z t k hk]
  exact congrArg _ (before i j z t L le_rfl ht)

theorem lap (k : Fin (L+1)) :
    ((relay i j inc L)^[L+1] z).2 k =
      load (ends i j ((dynamics inc)^[L-k.val] z.1)) (z.2 k) := by
  have e := first_pass i j z (L-k.val) k.val (by omega) (by omega)
  rw [show L-k.val+(k.val+1) = L+1 by omega] at e
  have f : (⟨L-(L-k.val),by omega⟩ : Fin (L+1)) = k := Fin.ext (by dsimp; omega)
  rw [f] at e
  exact e

theorem reset (periodic : (dynamics inc)^[L+1] z.1 = z.1) :
    (relay i j inc L)^[(L+1)+(L+1)] z = z := by
  rw [Function.iterate_add_apply]
  apply Prod.ext
  · rw [source,source,periodic,periodic]
  · funext k
    rw [lap,source,periodic,lap,load_twice]

def readAt (k : Fin (L+1)) (x : State inc L) : ℤ :=
  match x.2 k with
  | (some u,some v) => compareEnds u v
  | _ => 0

variable (p : Pair inc) (k : Fin (L+1))

theorem waiting (n : ℕ) (hn : n ≤ k.val) :
    readAt k ((relay i j inc L)^[n] (p,clean L)) = 0 := by
  unfold readAt
  rw [before i j _ n k.val (by omega) hn]
  rfl

theorem arrived (t : ℕ) (ht : t ≤ L) :
    readAt k ((relay i j inc L)^[t+(k.val+1)] (p,clean L)) =
      sample i j ((dynamics inc)^[t] p) := by
  unfold readAt
  rw [first_pass i j _ t k.val ht (by omega)]
  simp [clean,load_empty,pack,ends,sample]

theorem cleared (periodic : (dynamics inc)^[L+1] p = p) (t : ℕ) (ht : t ≤ L) :
    readAt k ((relay i j inc L)^[(t+(k.val+1))+(L+1)] (p,clean L)) = 0 := by
  rw [Function.iterate_add_apply]
  unfold readAt
  rw [first_pass i j _ t k.val ht (by omega),source,lap]
  dsimp only
  rw [periodic,show L-(L-t) = t by omega,load_twice]
  rfl

variable {X W : Type}
def count (u : Equiv.Perm X) (f : X → ℤ) (x : X) (n : ℕ) : ℤ :=
  ∑ t ∈ Finset.range n, f (u^[t] x)

theorem count_add (u : Equiv.Perm X) (f : X → ℤ) (x : X) (m n : ℕ) :
    count u f x (m+n) = count u f x m + count u f (u^[m] x) n := by
  unfold count
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  rw [add_comm m t,Function.iterate_add_apply]

theorem count_shift (u : Equiv.Perm X) (f : X → ℤ) (x : X) (n : ℕ) (e : u^[n] x = x) (s : ℕ) :
    count u f (u^[s] x) n = count u f x n := by
  have a := count_add u f x s n
  rw [add_comm s n,count_add,e] at a
  omega

theorem delayed_sum (periodic : (dynamics inc)^[L+1] p = p) :
    count (relay i j inc L) (readAt k) (p,clean L) ((L+1)+(L+1)) =
      count (dynamics inc) (sample i j) p (L+1) := by
  have e := reset i j (p,clean L) periodic
  rw [← count_shift _ _ _ _ e (k.val+1),count_add]
  have zero : count (relay i j inc L) (readAt k)
      ((relay i j inc L)^[L+1] ((relay i j inc L)^[k.val+1] (p,clean L))) (L+1) = 0 := by
    apply Finset.sum_eq_zero
    intro t ht
    rw [← Function.iterate_add_apply,← Function.iterate_add_apply,
      show t+(L+1)+(k.val+1) = t+(k.val+1)+(L+1) by omega]
    exact cleared i j p k periodic t (Nat.le_of_lt_succ (Finset.mem_range.mp ht))
  rw [zero,add_zero]
  apply Finset.sum_congr rfl
  intro t ht
  rw [← Function.iterate_add_apply]
  exact arrived i j p k t (Nat.le_of_lt_succ (Finset.mem_range.mp ht))

theorem double_count (n : ℕ) :
    total i j p n = count (dynamics inc) (sample i j) p n +
      count (dynamics inc) (sample i j) (dynamics inc p) n := by
  induction n with
  | zero => simp [PulseEnds.total,count]
  | succ n ih =>
    rw [PulseEnds.total,ih,kick,Function.iterate_succ_apply]
    unfold count
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    ring

-- Empty again iff the two blocks of *endpoint observations* agree.
theorem erase_iff (a b : Symbol × Symbol) :
    load a (load b empty) = empty ↔ a = b := by
  rw [load_empty]
  have test (u v : Symbol) : Equiv.swap (none : Option Symbol) (some u) (some v) = none ↔ u = v := by
    rw [← Equiv.apply_eq_iff_eq (Equiv.swap (none : Option Symbol) (some u))]
    simp [eq_comm]
  simp only [load,pack,empty,test,Prod.ext_iff]

theorem reusable :
    ((relay i j inc L)^[(L+1)+(L+1)] (p,clean L)).2 = clean L ↔
      ∀ t ≤ L, ends i j ((dynamics inc)^[t+(L+1)] p) = ends i j ((dynamics inc)^[t] p) := by
  rw [Function.iterate_add_apply,funext_iff]
  have pt (a : Fin (L+1)) :
      ((relay i j inc L)^[L+1] ((relay i j inc L)^[L+1] (p,clean L))).2 a = clean L a ↔
        ends i j ((dynamics inc)^[L-a.val+(L+1)] p) = ends i j ((dynamics inc)^[L-a.val] p) := by
    rw [lap,source,lap,Function.iterate_add_apply (dynamics inc) (L-a.val) (L+1)]
    exact erase_iff _ _
  constructor
  · intro h t ht
    have e := (pt ⟨L-t,by omega⟩).mp (h _)
    dsimp at e
    rwa [show L-(L-t) = t by omega] at e
  · exact fun h a => (pt a).mpr (h _ (by omega))

-- A sign drives a supplied reversible memory at the receiving site.
variable (P : Equiv.Perm W)

def motor (u : Equiv.Perm X) (f : X → ℤ) : Equiv.Perm (X × W) where
  toFun z := (u z.1,(P ^ f (u z.1)) z.2)
  invFun z := (u.symm z.1,(P ^ (-f z.1)) z.2)
  left_inv z := by simp [zpow_neg]
  right_inv z := by simp [zpow_neg]

theorem runs (u : Equiv.Perm X) (f : X → ℤ) (x : X) (w : W) (n : ℕ) :
    (motor P u f)^[n] (x,w) = (u^[n] x,(P ^ count u f (u x) n) w) := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']
    change (_, (P ^ f (u (u^[n] x))) ((P ^ count u f (u x) n) w)) = _
    have eq : u (u^[n] x) = u^[n] (u x) := by
      exact (Function.iterate_succ_apply' u n x).symm.trans (Function.iterate_succ_apply u n x)
    unfold count
    rw [eq,Finset.sum_range_succ,add_comm,zpow_add,Equiv.Perm.mul_apply]

theorem run_laps (u : Equiv.Perm X) (f : X → ℤ) (x : X) (w : W) (N n : ℕ)
    (e : u^[N] x = x) :
    (motor P u f)^[N*n] (x,w) = (x,(P ^ (count u f x N * (n : ℤ))) w) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have shift : count u f (u x) N = count u f x N := count_shift u f x N e 1
    rw [Nat.mul_succ,add_comm,Function.iterate_add_apply,ih,runs,e,shift,Nat.cast_succ,
        mul_add,mul_one,add_comm,zpow_add,Equiv.Perm.mul_apply]

theorem sample_count (b : E → Bool) (h : Corridor inc d D) (hd : 0 < D)
    (hi : d i = 0) (hj : d j = D) :
    count (dynamics inc) (sample i j) (scene inc d b 0) (4*travel D) =
      2*gain D * polarity (b i) (b j) := by
  have a := full_cycle b i j h hd hi hj
  rw [double_count] at a
  have e := count_shift _ (sample i j) _ _ (returns b h) 1
  rw [Function.iterate_one] at e
  rw [e] at a
  linarith

theorem compute (b : E → Bool) (h : Corridor inc d D) (hd : 0 < D) (hi : d i = 0)
    (hj : d j = D) (sized : L+1 = 4*travel D) (n : ℕ) (w : W) :
    (motor P (relay i j inc L) (readAt k))^[((L+1)+(L+1))*n] ((scene inc d b 0,clean L),w) =
      ((scene inc d b 0,clean L),(P ^ (2*gain D * polarity (b i) (b j) * (n : ℤ))) w) := by
  have e : (dynamics inc)^[L+1] (scene inc d b 0) = scene inc d b 0 := sized.symm ▸ returns b h
  have a := delayed_sum i j (scene inc d b 0) k e
  have m := sample_count i j b h hd hi hj
  rw [← sized] at m
  rw [run_laps P _ _ _ w _ n (reset i j (scene inc d b 0,clean L) e),a,m]

theorem archive (b : E → Bool) (h : Corridor inc d D) (hd : 0 < D) (hi : d i = 0)
    (hj : d j = D) (sized : L+1 = 4*travel D) (n : ℕ) (x : ExchangeRotor.Tape) :
    (motor ExchangeRotor.writer (relay i j inc L) (readAt k))^[((L+1)+(L+1))*n]
      ((scene inc d b 0,clean L),(0,x)) =
        let m := 2*gain D * polarity (b i) (b j) * (n : ℤ)
        ((scene inc d b 0,clean L),(m,ExchangeRotor.segment x m)) := by
  rw [compute i j k ExchangeRotor.writer b h hd hi hj sized n, PulseDirection.signed_archive]

-- Reversing just the source cannot undo an emission. After the next
-- update the first packet is still in flight, even if the source changed.
theorem in_flight (hl : 0 < L) (q : Pair inc) :
    (relay i j inc L (q,(relay i j inc L (p,clean L)).2)).2 ≠ clean L := by
  intro e
  have f := congrFun e ⟨1,by omega⟩
  rw [relay_bank,relay_bank] at f
  simp [roll,clean,empty,load] at f

end
end DeepThought.PulseRelay
