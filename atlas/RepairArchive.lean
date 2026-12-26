import Mathlib

/-! An autonomous permutation acts on a disturbed flag and hidden memory.
An error schedule is a set of ages. Age zero is the last update. -/
namespace DeepThought.RepairArchive
open Finset Function
open scoped Classical
noncomputable section

variable {H : Type} {T r : ℕ} {s : Finset ℕ}

def scripts (T r : ℕ) :=
  (range (r+1)).biUnion (fun i => (range T).powersetCard i)

theorem legal : s ∈ scripts T r ↔ (∀ i ∈ s, i < T) ∧ s.card ≤ r := by
  constructor
  · intro h
    obtain ⟨i,lo,mem⟩ := mem_biUnion.mp h
    obtain ⟨sub,eq⟩ := mem_powersetCard.mp mem
    exact ⟨fun j hj => mem_range.mp (sub hj),by rw [mem_range] at lo; omega⟩
  · rintro ⟨sub,le⟩
    exact mem_biUnion.mpr ⟨s.card,mem_range.mpr (by omega),
      mem_powersetCard.mpr ⟨fun i hi => mem_range.mpr (sub i hi),rfl⟩⟩

def price (T r : ℕ) := ∑ i ∈ range (r+1), T.choose i

theorem count (T r : ℕ) : (scripts T r).card = price T r := by
  have dis : Set.PairwiseDisjoint (↑(range (r+1)) : Set ℕ)
      (fun i => (range T).powersetCard i) := by
    intro i _ j _ ne
    exact disjoint_left.mpr (fun _ a b => ne
      ((mem_powersetCard.mp a).2.symm.trans (mem_powersetCard.mp b).2))
  simp [scripts,card_biUnion dis,price,card_powersetCard]

abbrev Gate (H : Type) := Equiv.Perm (Bool × H)

-- x(T) is the state before the first step, x(0) the state after the last.
-- Every displayed flag is false. A disturbance flips only that flag,
-- so the gate cannot consult a separate record of the disturbance.
def Run (U : Gate H) (T : ℕ) (s : Finset ℕ) (initial final : H) :=
  ∃ x : ℕ → H, x T = initial ∧ x 0 = final ∧
    ∀ i < T, U (decide (i ∈ s),x (i+1)) = (false,x i)

def Protects (U : Gate H) (blank : H) (T r : ℕ) :=
  ∀ s ∈ scripts T r, ∃ h, Run U T s blank h

def past (U : Gate H) (h : H) := (U.symm (false,h)).2
def label (U : Gate H) (h : H) := (U.symm (false,h)).1
def archive (U : Gate H) (T : ℕ) (h : H) :=
  (range T).filter (fun i => label U ((past U)^[i] h) = true)

variable {U : Gate H} {b h : H}

theorem inverse_path (p : Run U T s b h) :
    (past U)^[T] h = b ∧ ∀ i < T, (label U ((past U)^[i] h) = true ↔ i ∈ s) := by
  obtain ⟨x,start,stop,step⟩ := p
  have prev (i : ℕ) (lt : i < T) :
      U.symm (false,x i) = (decide (i ∈ s),x (i+1)) := by
    rw [← step i lt,U.symm_apply_apply]
  have path (i : ℕ) (le : i ≤ T) : (past U)^[i] h = x i := by
    induction i with
    | zero => exact stop.symm
    | succ i ih =>
      rw [iterate_succ_apply',ih (by omega)]
      exact congrArg Prod.snd (prev i (by omega))
  refine ⟨(path T le_rfl).trans start,?_⟩
  intro i lt
  rw [path i lt.le,label,prev i lt]
  simp

theorem recover (p : Run U T s b h) (hs : s ∈ scripts T r) : archive U T h = s := by
  ext i
  rw [archive,mem_filter,mem_range]
  by_cases lt : i < T
  · simp only [lt,true_and,(inverse_path p).2 i lt]
  exact iff_of_false (fun f => lt f.1) (fun e => lt ((legal.mp hs).1 i e))

abbrev Bank (T r : ℕ) := ↥(scripts T r)

def endState (ok : Protects U b T r) (e : Bank T r) :=
  Classical.choose (ok e.val e.property)

theorem reaches (ok : Protects U b T r) (e : Bank T r) :
    Run U T e.val b (endState ok e) := Classical.choose_spec (ok e.val e.property)

theorem separate (ok : Protects U b T r) : Injective (endState ok) := by
  intro x y eq
  apply Subtype.ext
  rw [← recover (reaches ok x) x.property,← recover (reaches ok y) y.property,eq]

theorem lower [Fintype H] (ok : Protects U b T r) : price T r ≤ Fintype.card H := by
  simpa only [Bank,Fintype.card_coe,count] using Fintype.card_le_of_injective _ (separate ok)

-- At equality every hidden state occurs, and has a unique T-step past.
theorem saturated [Fintype H] (ok : Protects U b T r)
    (size : Fintype.card H = price T r) (h : H) :
    (past U)^[T] h = b ∧ archive U T h ∈ scripts T r ∧ Run U T (archive U T h) b h := by
  have onto : Bijective (endState ok) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨separate ok,by rw [size]; simp only [Bank,Fintype.card_coe,count]⟩
  obtain ⟨e,rfl⟩ := onto.2 h
  have path := reaches ok e
  rw [recover path e.property]
  exact ⟨(inverse_path path).1,e.property,path⟩

theorem parent_fixed [Fintype H] (ok : Protects U b T r)
    (size : Fintype.card H = price T r) : past U b = b := by
  calc
    past U b = past U ((past U)^[T] b) := congrArg (past U) (saturated ok size b).1.symm
    _ = (past U)^[T] (past U b) := by rw [← iterate_succ_apply' (past U) T b,iterate_succ_apply]
    _ = b := (saturated ok size _).1

theorem stationary [Fintype H] (ok : Protects U b T r)
    (size : Fintype.card H = price T r) (spare : r < T) : U (false,b) = (false,b) := by
  have fixed := parent_fixed ok size
  have off : label U b = false := by
    by_contra bad
    have trueBit := Bool.eq_true_of_not_eq_false bad
    have all : archive U T b = range T := by
      ext i
      have e : (past U)^[i] b = b := Function.iterate_fixed fixed i
      simp [archive,e,trueBit]
    have bound := (legal.mp (saturated ok size b).2.1).2
    rw [all,card_range] at bound
    omega
  have eq : U.symm (false,b) = (false,b) := Prod.ext off fixed
  exact U.symm_apply_eq.mp eq |>.symm

-- Delete the last incoming bit and lower every remaining age by one.
def olderSet (w : Finset ℕ) := (w.erase 0).image Nat.pred

@[simp] theorem mem_olderSet {i : ℕ} : i ∈ olderSet s ↔ i+1 ∈ s := by
  rw [olderSet,mem_image]
  constructor
  · rintro ⟨j,hj,e⟩
    obtain ⟨ne,mem⟩ := mem_erase.mp hj
    rw [Nat.pred_eq_sub_one] at e
    rwa [show i+1 = j by omega]
  · intro f
    exact ⟨i+1,mem_erase.mpr ⟨by omega,f⟩,rfl⟩

theorem archive_injective [Fintype H] (ok : Protects U b T r)
    (size : Fintype.card H = price T r) : Injective (archive U T) := by
  have onto : Bijective (endState ok) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨separate ok,by rw [size]; simp only [Bank,Fintype.card_coe,count]⟩
  intro v w
  obtain ⟨a,rfl⟩ := onto.2 v
  obtain ⟨c,rfl⟩ := onto.2 w
  rw [recover (reaches ok a) a.property,recover (reaches ok c) c.property]
  exact fun e => congrArg (endState ok) (Subtype.ext e)

theorem past_archive [Fintype H] (ok : Protects U b T r)
    (size : Fintype.card H = price T r) (spare : r < T) (v : H) :
    archive U T (past U v) = olderSet (archive U T v) := by
  have off : label U b = false :=
    congrArg Prod.fst (U.symm_apply_eq.mpr (stationary ok size spare).symm)
  ext i
  rw [mem_olderSet,archive,archive,mem_filter,mem_range,mem_filter,mem_range,
    ← iterate_succ_apply (past U) i v]
  by_cases eq : i+1 = T
  · have last : (past U)^[i.succ] v = b := by
      rw [show i.succ = T from eq,(saturated ok size v).1]
    rw [last,off,eq]
    simp
  have iff : i < T ↔ i+1 < T := by omega
  rw [iff]

-- In a minimum store even the first unprotected output is constrained.
theorem echo [Fintype H] (ok : Protects U b T r)
    (size : Fintype.card H = price T r) (spare : r < T)
    (p : Run U T s b h) : (U (false,h)).1 = true ↔ T-1 ∈ s := by
  have old : T-1 ∈ archive U T h ↔ T-1 ∈ s := by
    rw [archive,mem_filter,mem_range,(inverse_path p).2 _ (by omega)]
    exact and_iff_right (by omega)
  rw [← old]
  constructor
  · intro bad
    by_contra absent
    let a := archive U T h
    have le := legal.mp (saturated ok size h).2.1
    have shift : a.image Nat.succ ∈ scripts T r := by
      apply legal.mpr
      refine ⟨?_,card_image_le.trans le.2⟩
      intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      have lt := le.1 j hj
      have ne : j ≠ T-1 := fun e => absent (e ▸ hj : T-1 ∈ a)
      omega
    obtain ⟨v,q⟩ := ok _ shift
    have prev : past U v = h := by
      apply archive_injective ok size
      rw [past_archive ok size spare,recover q shift]
      ext i
      simp [a]
    have zero : label U v = false := by
      have k := (inverse_path q).2 0 (by omega)
      simpa using k
    have inv : U.symm (false,v) = (false,h) := Prod.ext zero prev
    rw [← U.symm_apply_eq.mp inv] at bad
    contradiction
  · intro present
    by_contra fail
    let v := (U (false,h)).2
    have eq : U (false,h) = (false,v) := Prod.ext (by simpa using fail) rfl
    have prev : past U v = h := congrArg Prod.snd (U.symm_apply_eq.mpr eq.symm)
    rw [← prev,past_archive ok size spare,mem_olderSet] at present
    have lt := (legal.mp (saturated ok size v).2.1).1 _ present
    omega

-- Build a gate achieving the price. Specify one incoming edge per
-- corrected state, then extend this partial bijection to a permutation.
def older (w : Bank T r) : Bank T r := by
  refine ⟨olderSet w.val,legal.mpr ⟨?_,?_⟩⟩
  · intro i hi
    have lt := (legal.mp w.property).1 (i+1) (mem_olderSet.mp hi)
    omega
  · exact card_image_le.trans ((card_le_card (erase_subset _ _)).trans
      (legal.mp w.property).2)

def entry (w : Bank T r) := (decide (0 ∈ w.val),older w)

theorem entry_injective : Injective (entry (T := T) (r := r)) := by
  intro w v e
  have z := congrArg Prod.fst e
  have a : olderSet w.val = olderSet v.val := congrArg (fun p => p.2.val) e
  apply Subtype.ext
  ext i
  cases i with
  | zero => simpa [entry] using z
  | succ j => rw [← mem_olderSet,← mem_olderSet,a]

theorem complete_gate (T r : ℕ) :
    ∃ U : Gate (Bank T r), ∀ w, U (entry w) = (false,w) := by
  let i := entry (T := T) (r := r)
  let j : Bank T r → Bool × Bank T r := fun w => (false,w)
  have hi : Injective i := entry_injective
  have hj : Injective j := fun _ _ eq => congrArg Prod.snd eq
  let e := (Equiv.ofInjective i hi).symm.trans (Equiv.ofInjective j hj)
  refine ⟨e.extendSubtype,fun w => ?_⟩
  have t : i w ∈ Set.range i := ⟨w,rfl⟩
  rw [Equiv.extendSubtype_apply_of_mem e (i w) t]
  change ((Equiv.ofInjective j hj) ((Equiv.ofInjective i hi).symm
    ((Equiv.ofInjective i hi) w))).val = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem age (w : Bank T r) (i j : ℕ) :
    j ∈ (older^[i] w).val ↔ j+i ∈ w.val := by
  induction i generalizing j with
  | zero => simp
  | succ i ih =>
    rw [iterate_succ_apply']
    change j ∈ olderSet (older^[i] w).val ↔ _
    rw [mem_olderSet,ih,show j+1+i=j+i.succ by omega]

theorem attain (T r : ℕ) :
    ∃ (U : Gate (Bank T r)) (b : Bank T r),
      Protects U b T r ∧ Fintype.card (Bank T r) = price T r := by
  obtain ⟨U,rule⟩ := complete_gate T r
  let b : Bank T r := ⟨∅,legal.mpr (by simp)⟩
  refine ⟨U,b,?_,by simp only [Bank,Fintype.card_coe,count]⟩
  intro w hw
  let a : Bank T r := ⟨w,hw⟩
  refine ⟨a,fun i => older^[i] a,?_,rfl,?_⟩
  · apply Subtype.ext
    ext j
    rw [age]
    exact iff_of_false (fun m => by have := (legal.mp hw).1 _ m; omega) (notMem_empty _)
  · intro i _
    have m : 0 ∈ (older^[i] a).val ↔ i ∈ w := by simpa using age a i 0
    simpa only [entry,m,iterate_succ_apply' older i a] using rule (older^[i] a)

theorem unbounded [Fintype H] (U : Gate H) (b : H) :
    ¬ ∀ T, Protects U b T 1 := by
  intro f
  have bound := lower (f (Fintype.card H))
  simp [price,sum_range_succ] at bound

-- A single permutation works at every horizon given an unlimited
-- prepared supply. It sends the visible bit to position 1, position 0
-- to the display, and every other tape cell one place to the right.
def conveyor : Gate (ℤ → Bool) where
  toFun p := (p.2 0,fun j => if j = 1 then p.1 else p.2 (j-1))
  invFun q := (q.2 1,fun j => if j = 0 then q.1 else q.2 (j+1))
  left_inv := by
    intro p
    apply Prod.ext
    · simp
    · funext j
      by_cases e : j = 0 <;> simp [e]
  right_inv := by
    intro p
    apply Prod.ext
    · simp
    · funext j
      by_cases e : j = 1
      · simp [e]
      · simp [e,show j-1 ≠ 0 by omega]

def tape (s : Finset ℕ) (i : ℕ) (j : ℤ) : Bool :=
  if j > 0 then decide ((j-1).toNat+i ∈ s) else false

theorem all_horizons (T r : ℕ) :
    Protects conveyor (fun _ => false) T r := by
  intro w hw
  refine ⟨tape w 0,tape w,?_,rfl,?_⟩
  · funext j
    have none : (j-1).toNat+T ∉ w :=
      fun h => by have := (legal.mp hw).1 _ h; omega
    simp only [tape,decide_eq_false none,ite_self]
  · intro i _
    apply Prod.ext
    · simp [conveyor,tape]
    · funext j
      by_cases e : j = 1
      · simp [conveyor,tape,e]
      by_cases pos : 0 < j
      · have eq : (j-1-1).toNat+(i+1) = (j-1).toNat+i := by omega
        change (if j = 1 then decide (i ∈ w) else tape w (i+1) (j-1)) = tape w i j
        simp only [ite_eq_right e,tape,ite_eq_left pos,ite_eq_left (show 0 < j-1 by omega),eq]
      · change (if j = 1 then decide (i ∈ w) else tape w (i+1) (j-1)) = tape w i j
        simp only [ite_eq_right e,tape,ite_eq_right pos,ite_eq_right (show ¬ 0 < j-1 by omega)]

end
end DeepThought.RepairArchive
