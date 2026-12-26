import PulseRelay

/-! A passing signal perturbs just the probe seen by one reversible sender.
The source clock and the far sender remain untouched. -/
namespace DeepThought.PulseTrain
open ExchangePulse PulseWake PulseEcho PulseEnds PulseRelay
open PulseDirection (invert)
open scoped Classical
noncomputable section

abbrev Train := ℤ → Bool
abbrev Code (L : ℕ) := Fin (L+1) → Fin 3
abbrev Machine (inc : V → E → Prop) (L : ℕ) := Train × State inc L

def shift : Equiv.Perm Train where
  toFun w x := w (x+1)
  invFun w x := w (x-1)
  left_inv w := by funext x; simp
  right_inv w := by funext x; simp

theorem passing (w : Train) (t : ℕ) (x : ℤ) : (shift^[t] w) x = w (x+t) := by
  induction t generalizing x with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    change (shift^[t] w) (x+1) = _
    rw [ih]
    congr 1
    omega

def other (a : Symbol) : Symbol := (invert a.1,invert a.2)
def drive (on : Bool) (a : Symbol × Symbol) := (if on then other a.1 else a.1,a.2)
def delta (x y : Bool) : Fin 3 := if x = y then 0 else if x then 1 else 2
def store (r : Fin 3) (a : Symbol) : Packet :=
  (if r = 0 then none else if r = 1 then some (other a) else some a,none)

-- A pair of visits is two transpositions. Different transpositions on
-- three letters give the two orientations of a three-cycle.
set_option maxHeartbeats 1600000 in
theorem visits (x y : Bool) (a : Symbol × Symbol) (ne : other a.1 ≠ a.1) (r : Fin 3) :
    load (drive y a) (load (drive x a) (store r a.1)) = store (r + delta x y) a.1 := by
  fin_cases r <;> cases x <;> cases y <;>
    norm_num [load,drive,store,delta,Equiv.swap_apply_def,ne,Ne.symm ne,Fin.add_def]

theorem distinct (a : Symbol) (ne : other a ≠ a) : Function.Injective (fun r => store r a) := by
  intro r s e
  fin_cases r <;> fin_cases s <;> simp_all [store,Ne.symm ne]

variable {V E : Type} {inc : V → E → Prop} {L : ℕ} (i j : E)

theorem different (present : ∃ v, inc v i) (p : Pair inc) : other (probe i p) ≠ probe i p := by
  have eq : ∀ x : Symbol, other x = x → x = (none,none) := by decide
  obtain ⟨v,h⟩ := present
  intro e
  have a := eq _ e
  exact p.property v ⟨i,h,congrArg Prod.fst a⟩ ⟨i,h,congrArg Prod.snd a⟩

def driven (inc : V → E → Prop) (L : ℕ) (x : Bool) : Equiv.Perm (State inc L) where
  toFun z := (dynamics inc z.1,roll (drive x (ends i j z.1)) z.2)
  invFun z := ((dynamics inc).symm z.1,
    unroll (drive x (ends i j ((dynamics inc).symm z.1))) z.2)
  left_inv z := by simp [undo]
  right_inv z := by simp [redo]

def tick (inc : V → E → Prop) (L : ℕ) : Equiv.Perm (Machine inc L) where
  toFun z := (shift z.1, driven i j inc L (z.1 0) z.2)
  invFun z := (shift.symm z.1, (driven i j inc L ((shift.symm z.1) 0)).symm z.2)
  left_inv z := by simp
  right_inv z := by simp

variable (z : Machine inc L)

theorem channel (t : ℕ) : ((tick i j inc L)^[t] z).1 = shift^[t] z.1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact congrArg shift ih

theorem clock (t : ℕ) : ((tick i j inc L)^[t] z).2.1 = (dynamics inc)^[t] z.2.1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact congrArg (dynamics inc) ih

theorem moved (t : ℕ) :
    ((tick i j inc L)^[t+1] z).2.2 = roll
      (drive (z.1 t) (ends i j ((dynamics inc)^[t] z.2.1))) (((tick i j inc L)^[t] z).2.2) := by
  rw [Function.iterate_succ_apply',← clock i j z t]
  have e : ((tick i j inc L)^[t] z).1 0 = z.1 t := by rw [channel,passing,zero_add]
  rw [← e]
  rfl

theorem incoming (n k : ℕ) (hk : k ≤ L) (hn : n ≤ k) :
    ((tick i j inc L)^[n] z).2.2 ⟨k,by omega⟩ = z.2.2 ⟨k-n,by omega⟩ := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [moved,roll,ite_eq_right (show k ≠ 0 by omega),ih (k-1) (by omega) (by omega)]
    apply congrArg z.2.2
    apply Fin.ext
    dsimp
    omega

theorem transport (t k : ℕ) (ht : t ≤ L) (hk : k ≤ L) :
    ((tick i j inc L)^[t+(k+1)] z).2.2 ⟨k,by omega⟩ =
      load (drive (z.1 t) (ends i j ((dynamics inc)^[t] z.2.1))) (z.2.2 ⟨L-t,by omega⟩) := by
  induction k with
  | zero =>
    rw [moved,roll,ite_eq_left (show (0:ℕ) = 0 from rfl)]
    exact congrArg _ (incoming i j z t L le_rfl ht)
  | succ k ih =>
    rw [← Nat.add_assoc,moved,roll,ite_eq_right (show k+1 ≠ 0 by omega)]
    exact ih (by omega)

theorem rotation (k : Fin (L+1)) :
    ((tick i j inc L)^[L+1] z).2.2 k =
      load (drive (z.1 (L-k.val : ℕ)) (ends i j ((dynamics inc)^[L-k.val] z.2.1))) (z.2.2 k) := by
  have e := transport i j z (L-k.val) k.val (by omega) (by omega)
  rw [show L-k.val+(k.val+1) = L+1 by omega] at e
  have f : (⟨L-(L-k.val),by omega⟩ : Fin (L+1)) = k := Fin.ext (by dsimp; omega)
  rw [f] at e
  exact e

def image (i : E) (p : Pair inc) (m : Code L) : Bank L :=
  fun a => store (m a) (probe i ((dynamics inc)^[L-a.val] p))

def traceCode (L : ℕ) (w : Train) : Code L := fun a =>
  delta (w (L-a.val : ℕ)) (w ((L-a.val : ℕ) + ((L+1 : ℕ) : ℤ)))

variable (p : Pair inc) (w : Train)

theorem vacant : image i p (0 : Code L) = clean L := by
  funext a
  simp [image,store,clean,empty]

theorem unique_code (present : ∃ v, inc v i) :
    Function.Injective (image i p (L:=L)) := by
  intro a b h
  funext k
  exact distinct _ (different i present _) (congrFun h k)

theorem write_block (present : ∃ v, inc v i) (periodic : (dynamics inc)^[L+1] p = p) (m : Code L) :
    ((tick i j inc L)^[(L+1)+(L+1)] (w,p,image i p m)).2 =
      (p,image i p (m + traceCode L w)) := by
  rw [Function.iterate_add_apply]
  apply Prod.ext
  · rw [clock,clock]
    exact (congrArg ((dynamics inc)^[L+1]) periodic).trans periodic
  · funext k
    rw [rotation,channel,passing,clock,rotation]
    dsimp only
    rw [periodic]
    exact visits _ _ _ (different i present _) _

def slot (L t : ℕ) : Fin (L+1) := ⟨L-t,by omega⟩

-- The three input patterns are 00, 10, 01. The second all-equal
-- choice 11 also leaves the stored trit unchanged.
def pulses (m : Code L) : Train := fun n =>
  if n < 0 ∨ n ≥ 2*(L+1 : ℤ) then false else
  if n < (L+1 : ℤ) then decide (m (slot L n.toNat) = 1)
  else decide (m (slot L (n.toNat-(L+1))) = 2)

theorem finite_train (m : Code L) (n : ℤ) (outside : n < 0 ∨ n ≥ 2*(L+1 : ℤ)) :
    pulses m n = false := by simp [pulses,outside]

theorem records (m : Code L) : traceCode L (pulses m) = m := by
  funext a
  have left : pulses m (L-a.val : ℕ) = decide (m a = 1) := by
    unfold pulses
    rw [ite_eq_right (by omega),ite_eq_left (by omega)]
    have e : slot L ((L-a.val : ℕ) : ℤ).toNat = a := Fin.ext (by dsimp [slot]; omega)
    rw [e]
  have right : pulses m ((L-a.val : ℕ) + ((L+1 : ℕ) : ℤ)) = decide (m a = 2) := by
    unfold pulses
    rw [ite_eq_right (by omega),ite_eq_right (by omega)]
    have e : slot L ((((L-a.val : ℕ) : ℤ) + ((L+1 : ℕ) : ℤ)).toNat-(L+1)) = a :=
      Fin.ext (by dsimp [slot]; omega)
    rw [e]
  unfold traceCode
  rw [left,right]
  generalize m a = b
  fin_cases b <;> decide

theorem from_clean (present : ∃ v, inc v i) (periodic : (dynamics inc)^[L+1] p = p) (m : Code L) :
    ((tick i j inc L)^[(L+1)+(L+1)] (pulses m,p,clean L)).2 = (p,image i p m) := by
  have h := write_block i j p (pulses m) present periodic (0 : Code L)
  rwa [vacant,records,zero_add] at h

theorem exact_range (present : ∃ v, inc v i) (periodic : (dynamics inc)^[L+1] p = p) :
    Set.range (fun v : Train => ((tick i j inc L)^[(L+1)+(L+1)] (v,p,clean L)).2.2) =
    Set.range (image i p (L:=L)) := by
  ext bank
  constructor
  · rintro ⟨v,rfl⟩
    have h := write_block i j p v present periodic (0 : Code L)
    rw [vacant,zero_add] at h
    exact ⟨traceCode L v,(congrArg Prod.snd h).symm⟩
  · rintro ⟨m,rfl⟩
    exact ⟨pulses m,congrArg Prod.snd (from_clean i j p present periodic m)⟩

theorem bank_capacity (present : ∃ v, inc v i) (periodic : (dynamics inc)^[L+1] p = p) :
    Nat.card (Set.range (fun v : Train =>
      ((tick i j inc L)^[(L+1)+(L+1)] (v,p,clean L)).2.2)) = 3^(L+1) := by
  rw [exact_range i j p present periodic]
  have e := Equiv.ofInjective (image i p (L:=L)) (unique_code i p present)
  rw [← Nat.card_congr e,Nat.card_eq_fintype_card]
  simp [Code]

theorem no_reset (present : ∃ v, inc v i) (periodic : (dynamics inc)^[L+1] p = p)
    (a b : Code L) (e :
    ((tick i j inc L)^[(L+1)+(L+1)] (w,p,image i p a)).2.2 =
    ((tick i j inc L)^[(L+1)+(L+1)] (w,p,image i p b)).2.2) : a = b := by
  rw [write_block i j p w present periodic,write_block i j p w present periodic] at e
  exact add_right_cancel (unique_code i p present e)

-- A train that has gone by can no longer affect the clock or its wires.
def gone (w : Train) := ∀ x : ℤ, 0 ≤ x → w x = false

theorem departed (m : Code L) :
    gone (shift^[(L+1)+(L+1)] (pulses m)) := by
  intro x hx
  rw [passing]
  exact finite_train m _ (by omega)

theorem after (quiet : gone z.1) (n : ℕ) :
    ((tick i j inc L)^[n] z).2 = (relay i j inc L)^[n] z.2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    change driven i j inc L (((tick i j inc L)^[n] z).1 0) _ = _
    rw [channel,passing,quiet _ (by omega),ih]
    rfl

theorem keep (present : ∃ v, inc v i) (periodic : (dynamics inc)^[L+1] p = p)
    (m : Code L) (n : ℕ) :
    ((tick i j inc L)^[n+((L+1)+(L+1))] (pulses m,p,clean L)).2 =
      (relay i j inc L)^[n] (p,image i p m) := by
  rw [Function.iterate_add_apply]
  have quiet : gone (((tick i j inc L)^[(L+1)+(L+1)] (pulses m,p,clean L)).1) := by
    rw [channel]
    exact departed m
  rw [after i j _ quiet,from_clean i j p present periodic]

end
end DeepThought.PulseTrain
