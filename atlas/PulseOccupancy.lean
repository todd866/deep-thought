import PulseUse
import WireClock

/-! Exact binary language of a passive packet sensor on the near wire. -/
namespace DeepThought.PulseOccupancy
open ExchangePulse PulseWake PulseEcho PulseRelay PulseTrain WireClock
open scoped Classical
noncomputable section

variable {V E : Type} {inc : V → E → Prop} {L D : ℕ} {d : E → ℕ}
variable (i j : E) (p : Pair inc) (k : Fin (L+1)) (m : Code L)

def pair (r : Fin 3) : Bool × Bool := (decide (r ≠ 2),decide (r ≠ 0))

theorem pair_inj : Function.Injective pair := by
  intro x y
  revert x y
  decide

theorem states (r : Fin 3) (a : Symbol × Symbol) (ne : other a.1 ≠ a.1) :
    ((load a (store r a.1)).1.isSome,(store r a.1).1.isSome) = pair r := by
  fin_cases r <;> simp [pair,load,store,Equiv.swap_apply_def,ne]

-- k+1 is the fixed flight time from sender to tap.
def observed (t : ℕ) : Bool :=
  ((((relay i j inc L)^[t+(k.val+1)] (p,image i p m)).2 k).1).isSome

theorem opposite_samples (present : ∃ v, inc v i) (periodic : (dynamics inc)^[L+1] p = p)
    (t : ℕ) (ht : t < L+1) :
    (observed i j p k m t,observed i j p k m (t+(L+1))) = pair (m (slot L t)) := by
  have le : t ≤ L := by omega
  unfold observed
  rw [show t+(L+1)+(k.val+1) = t+(k.val+1)+(L+1) by omega,
    Function.iterate_add_apply _ (t+(k.val+1)) (L+1),
    first_pass i j _ t k.val le (by omega),first_pass i j _ t k.val le (by omega),source,lap]
  dsimp only
  rw [periodic,show L-(L-t) = t by omega,load_twice]
  dsimp only [image]
  rw [show L-(L-t) = t by omega]
  exact states _ (ends i j ((dynamics inc)^[t] p)) (different i present _)

theorem legal_word (present : ∃ v, inc v i) (periodic : (dynamics inc)^[L+1] p = p) :
    Legal (L+1) (observed i j p k m) := by
  apply first_lap (by omega)
  · intro t
    unfold observed
    rw [show t+(L+1+(L+1))+(k.val+1) = t+(k.val+1)+(L+1+(L+1)) by omega,
      Function.iterate_add_apply _ (t+(k.val+1)) ((L+1)+(L+1)),
      PulseRelay.reset i j (p,image i p m) periodic]
  · intro t ht
    have h := opposite_samples i j p k m present periodic t ht
    have a : ∀ r : Fin 3, (pair r).1 = false → (pair r).2 = true := by decide
    exact (congrArg Prod.snd h).trans ∘ (a _) ∘
      (fun e => (congrArg Prod.fst h).symm.trans e)

def decode (x y : Bool) : Fin 3 := if x then (if y then 1 else 0) else 2

theorem inverse (x y : Bool) (h : x = false → y = true) : pair (decode x y) = (x,y) := by
  revert x y
  decide

def recover (L : ℕ) (w : Word) : Code L :=
  fun a => decode (w (L-a.val)) (w (L-a.val+(L+1)))

theorem recover_memory (present : ∃ v, inc v i) (periodic : (dynamics inc)^[L+1] p = p) :
    recover L (observed i j p k m) = m := by
  funext a
  have e := opposite_samples i j p k m present periodic (L-a.val) (by omega)
  have eq : slot L (L-a.val) = a := Fin.ext (by dsimp [slot]; omega)
  rw [eq] at e
  have d : ∀ r : Fin 3, decode (pair r).1 (pair r).2 = r := by decide
  unfold recover
  exact (congrArg (fun a => decode a.1 a.2) e).trans (d _)

theorem every_word (present : ∃ v, inc v i) (periodic : (dynamics inc)^[L+1] p = p)
    (w : Word) (h : Legal (L+1) w) : observed i j p k (recover L w) = w := by
  let u := observed i j p k (recover L w)
  have z (t : ℕ) (ht : t < L+1) : (u t,u (t+(L+1))) = (w t,w (t+(L+1))) := by
    have e := opposite_samples i j p k (recover L w) present periodic t ht
    dsimp only [recover,slot] at e
    rw [show L-(L-t) = t by omega] at e
    exact e.trans (inverse _ _ (h.pair t))
  have twice (s : ℕ) (hs : s < (L+1)+(L+1)) : u s = w s := by
    by_cases early : s < L+1
    · exact congrArg Prod.fst (z s early)
    have e := congrArg Prod.snd (z (s-(L+1)) (by omega))
    dsimp only at e
    rwa [show s-(L+1)+(L+1) = s by omega] at e
  funext t
  rw [WireClock.reduce (legal_word i j p k (recover L w) present periodic).cycle t,
    WireClock.reduce h.cycle t]
  exact twice _ (Nat.mod_lt _ (by omega))

-- The witness is an actual passing train on an initially empty machine.
def emitted (v : Train) (t : ℕ) :=
  (((((tick i j inc L)^[t+(k.val+1)+((L+1)+(L+1))] (v,p,clean L)).2.2 k).1).isSome)

theorem written (present : ∃ v, inc v i) (periodic : (dynamics inc)^[L+1] p = p) :
    emitted i j p k (pulses m) = observed i j p k m := by
  funext t
  unfold emitted observed
  rw [keep i j p present periodic m (t+(k.val+1))]

theorem language (present : ∃ v, inc v i) (periodic : (dynamics inc)^[L+1] p = p) :
    Set.range (fun a : Code L => emitted i j p k (pulses a)) = {w | Legal (L+1) w} := by
  ext w
  constructor
  · rintro ⟨a,rfl⟩
    change Legal (L+1) (emitted i j p k (pulses a))
    rw [written i j p k a present periodic]
    exact legal_word i j p k a present periodic
  · intro h
    exact ⟨recover L w,(written i j p k _ present periodic).trans (every_word i j p k present periodic w h)⟩

def prefixRead {H : ℕ} (read : (Fin H → Bool) → ℕ) (w : Word) :=
  read (fun t => w t.val)

-- A reader uses only the next H bits. It must advance on every live
-- record, even if its initial phase is different for different memories.
def CanRead (M H : ℕ) :=
  ∃ read : (Fin H → Bool) → ℕ, ∀ a : Code L,
    let w := emitted i j p k (pulses a)
    (∃ t, w t = false) → prefixRead read w < M ∧
      prefixRead read (move w 1) = (prefixRead read w+1)%M

theorem sharp (present : ∃ v, inc v i) (periodic : (dynamics inc)^[L+1] p = p)
    (shape : (L+1)%8 = 4) (M H : ℕ) (hm : 2 ≤ M) :
    CanRead i j p k M H ↔ M ∣ 8 ∧ (L+1)+(L+1) ≤ H := by
  rw [← exact_clock shape hm]
  constructor
  · rintro ⟨read,g⟩
    have a (w : Word) (h : Live (L+1) w) : prefixRead read w < M ∧
        prefixRead read (move w 1) = (prefixRead read w+1)%M := by
      have e : w ∈ Set.range (fun v : Code L => emitted i j p k (pulses v)) := by
        rw [language i j p k present periodic]
        exact h.toLegal
      obtain ⟨v,rfl⟩ := e
      exact g v h.vacancy
    refine ⟨prefixRead read,fun w h => (a w h).1,fun w h => (a w h).2,?_⟩
    intro w v _ _ eq
    exact congrArg read (funext fun t => eq _ t.isLt)
  · rintro ⟨f,r⟩
    let S := fun data : Fin H → Bool => {w : Word | Live (L+1) w ∧ ∀ t : Fin H, w t.val = data t}
    let read := fun data => f (select (S data))
    have agree (w : Word) (h : Live (L+1) w) : prefixRead read w = f w := by
      let data := fun t : Fin H => w t.val
      have ne : (S data).Nonempty := ⟨w,h,fun _ => rfl⟩
      have e : select (S data) ∈ S data := by
        unfold select
        rw [dite_eq_left ne]
        exact ne.some_mem
      exact r.window _ _ e.1 h (fun t ht => e.2 ⟨t,ht⟩)
    refine ⟨read,?_⟩
    intro v w vac
    have h : Live (L+1) w := by
      refine ⟨?_,vac⟩
      have e : w ∈ Set.range (fun a : Code L => emitted i j p k (pulses a)) := ⟨v,rfl⟩
      rw [language i j p k present periodic] at e
      exact e
    rw [agree _ h,agree _ (moved h 1)]
    exact ⟨r.range w h,r.step w h⟩

theorem corridor_clock (b : E → Bool) (h : Corridor inc d D)
    (sized : L+1 = 4*travel D) (M H : ℕ) (hm : 2 ≤ M) :
    CanRead i j (scene inc d b 0) k M H ↔ M ∣ 8 ∧ 8*travel D ≤ H := by
  have e : (dynamics inc)^[L+1] (scene inc d b 0) = scene inc d b 0 := sized.symm ▸ returns b h
  have shape : (L+1)%8 = 4 := by rw [sized]; unfold travel; omega
  rw [sharp i j _ k (h.outwards.present i) e shape M H hm]
  omega

theorem from_signal (present : ∃ v, inc v i) (periodic : (dynamics inc)^[L+1] p = p) :
    recover L (emitted i j p k (pulses m)) = m := by
  rw [written i j p k m present periodic,recover_memory i j p k m present periodic]

-- With the writing boundary known, two laps also recover every slot.
-- The last bit cannot be omitted even though each slot has only three states.
theorem exact_memory (present : ∃ v, inc v i) (periodic : (dynamics inc)^[L+1] p = p) (H : ℕ) :
    (∃ read : (Fin H → Bool) → Code L, ∀ a : Code L,
      read (fun t => emitted i j p k (pulses a) t.val) = a) ↔ (L+1)+(L+1) ≤ H := by
  constructor
  · rintro ⟨read,ok⟩
    by_contra! short
    let a : Code L := fun _ => 1
    let b : Code L := fun j => if j.val = 0 then 0 else 1
    have one : emitted i j p k (pulses a) = fun _ => true := by
      apply Eq.trans (written i j p k a present periodic)
      have yes : Legal (L+1) (fun _ => true) := ⟨fun _ => rfl,fun _ _ => rfl⟩
      exact every_word i j p k present periodic _ yes
    have agree : (fun t : Fin H => emitted i j p k (pulses b) t.val) =
        fun t : Fin H => emitted i j p k (pulses a) t.val := by
      funext t
      rw [one,written i j p k b present periodic]
      by_cases early : t.val < L+1
      · have e := congrArg Prod.fst (opposite_samples i j p k b present periodic t.val early)
        dsimp only at e
        rw [e]
        unfold b
        split <;> rfl
      · have e := congrArg Prod.snd (opposite_samples i j p k b present periodic
          (t.val-(L+1)) (by omega))
        dsimp only at e
        rw [show t.val-(L+1)+(L+1) = t.val by omega] at e
        have ne : (slot L (t.val-(L+1))).val ≠ 0 := by dsimp [slot]; omega
        rw [e]
        unfold b
        rw [ite_eq_right ne]
        rfl
    have eq : b = a := (ok b).symm.trans ((congrArg read agree).trans (ok a))
    have e := congrFun eq 0
    simp [a,b] at e
  · intro enough
    refine ⟨fun data => recover L (fun n => if h : n < H then data ⟨n,h⟩ else false),?_⟩
    intro a
    have e := from_signal i j p k a present periodic
    funext r
    have point := congrFun e r
    unfold recover at *
    dsimp only
    rw [dite_eq_left (by omega),dite_eq_left (by omega)]
    exact point

-- A constant sensor can coexist with a nonzero signed computation.
theorem full_and_running (b : E → Bool) (h : Corridor inc d D)
    (hd : 0 < D) (hi : d i = 0) (hj : d j = D) (sized : L+1 = 4*travel D) :
    let x := scene inc d b 0
    let a : Code L := fun _ => 1
    emitted i j x k (pulses a) = (fun _ => true) ∧
    PulseRelay.count (relay i j inc L) (readAt k) (x,image i x a) ((L+1)+(L+1)) =
      -(2*PulseEnds.gain D * PulseEnds.polarity (b i) (b j)) := by
  have e : (dynamics inc)^[L+1] (scene inc d b 0) = scene inc d b 0 := sized.symm ▸ returns b h
  dsimp only
  constructor
  · rw [written i j _ k _ (h.outwards.present i) e]
    have yes : Legal (L+1) (fun _ => true) := ⟨fun _ => rfl,fun _ _ => rfl⟩
    exact every_word i j _ k (h.outwards.present i) e _ yes
  · rw [PulseUse.block_count i j _ k _ e]
    have a := sample_count i j b h hd hi hj
    rw [← sized] at a
    simp [PulseUse.signal,PulseUse.weight,PulseUse.raw,← a,PulseRelay.count,Finset.sum_neg_distrib]

-- Conversely the sensor can change with no command at any later time.
theorem live_and_still (present : ∃ v, inc v i) (periodic : (dynamics inc)^[L+1] p = p) :
    let a : Code L := fun _ => 2
    Live (L+1) (emitted i j p k (pulses a)) ∧
      ∀ t, PulseUse.future i j p k a t = 0 := by
  let a : Code L := fun _ => 2
  dsimp only
  rw [written i j p k a present periodic]
  constructor
  · refine ⟨legal_word i j p k a present periodic,0,?_⟩
    exact congrArg Prod.fst (opposite_samples i j p k a present periodic 0 (by omega))
  · intro t
    change PulseUse.future i j p k a t = 0
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      by_cases early : t ≤ L
      · unfold PulseUse.future
        rw [PulseUse.first i j p k a t early]
        simp [PulseUse.signal,PulseUse.weight,a]
      by_cases mid : t < (L+1)+(L+1)
      · unfold PulseUse.future
        rw [show t+(k.val+1) = (t-(L+1)+(k.val+1))+(L+1) by omega,
          PulseUse.second i j p k a periodic _ (by omega)]
      rw [show t = t-((L+1)+(L+1))+((L+1)+(L+1)) by omega,
        PulseUse.repeats i j p k a periodic]
      exact ih _ (by omega)

end
end DeepThought.PulseOccupancy
