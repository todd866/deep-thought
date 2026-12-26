import Mathlib

/-! An internal controller runs a prescribed probe schedule from the visible
post-update flag alone. Its counter stops on mismatches. -/
namespace DeepThought.RepairObserver
open Function Finset
open scoped Classical
noncomputable section

variable {H Q : Type} {f : ℕ → Bool} {P : Finset ℕ} {T K t i : ℕ}

abbrev Gate (H : Type) := Equiv.Perm (Bool × H)

def toggle (p : Prop) (x : Bool × H) := (if p then !x.1 else x.1, x.2)

theorem twice (p : Prop) (x : Bool × H) : toggle p (toggle p x) = x := by
  by_cases h : p <;> simp [toggle,h]

-- The inverse first recovers q using the still visible output flag.
def coupled (U : Gate H) (a : Equiv.Perm Q) (fire : Q → Prop) :
    Equiv.Perm ((Bool × H) × Q) where
  toFun v := let y := U (toggle (fire v.2) v.1)
             (y, if y.1 then v.2 else a v.2)
  invFun w := let q := if w.1.1 then w.2 else a.symm w.2
              (toggle (fire q) (U.symm w.1), q)
  left_inv := by
    rintro ⟨x,q⟩
    by_cases h : (U (toggle (fire q) x)).1 = true <;> simp [h,twice]
  right_inv := by
    rintro ⟨y,q⟩
    cases h : y.1 <;> simp [h,twice]

-- t is the number of completed updates. The initial reading is never counted.
def countClear (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | t+1 => countClear f t + if f (t+1) then 0 else 1

theorem monotone_count (f : ℕ → Bool) : Monotone (countClear f) :=
  monotone_nat_of_le_succ fun n => by rw [countClear]; omega

theorem earlier (lt : t < i) (clear : f i = false) :
    countClear f t < countClear f i := by
  cases i with
  | zero => omega
  | succ i =>
    have h := monotone_count f (show t ≤ i by omega)
    rw [countClear,clear]
    simp only [Bool.false_eq_true,↓reduceIte]
    omega

theorem isolated (pre : f i = false) (post : f (i+1) = false)
    (eq : countClear f t = countClear f i) : t = i := by
  rcases lt_trichotomy t i with h | h | h
  · exact False.elim ((earlier h pre).ne eq)
  · exact h
  have a := earlier (Nat.lt_succ_self i) post
  have b := monotone_count f (show i+1 ≤ t from h)
  exact False.elim ((a.trans_le b).ne eq.symm)

structure Plan (f : ℕ → Bool) (P : Finset ℕ) (T K : ℕ) : Prop where
  positive : 0 < T
  last : f T = false
  size : countClear f T = K
  clean : ∀ i ∈ P, i < T ∧ f i = false ∧ f (i+1) = false

variable (s : Plan f P T K)
include s

theorem below (h : t < T) : countClear f t < K :=
  s.size ▸ earlier h s.last

theorem positive_size : 0 < K := by
  simpa [countClear] using below s s.positive

def mask (f : ℕ → Bool) (P : Finset ℕ) (q : ZMod K) : Prop :=
  q.val ∈ P.image (countClear f)

variable {M : ℕ}

theorem fires (room : K ≤ M) (h : t < T) :
    mask f P (countClear f t : ZMod M) ↔ t ∈ P := by
  rw [mask,ZMod.val_natCast_of_lt ((below s h).trans_le room),mem_image]
  constructor
  · rintro ⟨i,hi,eq⟩
    obtain ⟨_,a,b⟩ := s.clean i hi
    exact (isolated a b eq.symm).symm ▸ hi
  · exact fun a => ⟨t,a,rfl⟩

def machine (U : Gate H) (f : ℕ → Bool) (P : Finset ℕ) (K : ℕ) :=
  coupled U (Equiv.addRight (1 : ZMod K)) (mask f P)

variable {U : Gate H} {x : ℕ → Bool × H}

-- Prefix agreement concerns observations. The hidden states may be different.
theorem follows (room : K ≤ M) (endAt : t ≤ T)
    (path : ∀ j < t, U (toggle (j ∈ P) (x j)) = x (j+1))
    (same : ∀ j < t, (x (j+1)).1 = f (j+1)) :
    (machine U f P M)^[t] (x 0,0) = (x t,(countClear f t : ZMod M)) := by
  induction t with
  | zero => simp [countClear]
  | succ t ih =>
    have h := ih (by omega) (fun j hj => path j (by omega)) (fun j hj => same j (by omega))
    rw [iterate_succ_apply',h]
    simp only [machine,coupled,Equiv.coe_fn_mk,Equiv.coe_addRight,fires s room endAt,
      path t (by omega),same t (by omega),countClear]
    cases f (t+1) <;> simp

-- The target is zero for the wrapping design and K with one extra state.
def signal (fire : Q → Prop) (target : Q) (v : (Bool × H) × Q) : Option Bool :=
  if v.1.1 then (if fire v.2 then some false else none)
  else if v.2 = target then some true else none

theorem quiet (room : K ≤ M) (lt : t+1 < T) (same : (x (t+1)).1 = f (t+1)) :
    signal (mask f P) (K : ZMod M) (x (t+1),countClear f (t+1)) = none := by
  rw [signal,same]
  cases h : f (t+1) with
  | true =>
    have a : t+1 ∉ P := fun hp => by simpa [h] using (s.clean _ hp).2.1
    simp [fires s room lt,a]
  | false =>
    have pos := earlier (Nat.zero_lt_succ t) h
    have ne : (countClear f (t+1) : ZMod M) ≠ (K : ZMod M) := by
      intro eq
      have a := congrArg ZMod.val eq
      rw [ZMod.val_natCast_of_lt ((below s lt).trans_le room)] at a
      rcases room.eq_or_lt with rfl | more
      · rw [ZMod.natCast_self,ZMod.val_zero] at a
        exact (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) pos)) a
      · rw [ZMod.val_natCast_of_lt more] at a
        exact (below s lt).ne a
    simp [ne]

theorem finish (M : ℕ) (same : (x T).1 = f T) :
    signal (mask f P) (K : ZMod M) (x T,countClear f T) = some true := by
  simp [signal,same,s.last,s.size]

theorem fault (room : K ≤ M) (atProbe : t ∈ P)
    (path : ∀ j < t, U (toggle (j ∈ P) (x j)) = x (j+1))
    (same : ∀ j < t, (x (j+1)).1 = f (j+1))
    (bad : (U (toggle True (x t))).1 = true) :
    signal (mask f P) (K : ZMod M)
      ((machine U f P M)^[t+1] (x 0,0)) = some false := by
  have h := (s.clean t atProbe).1
  rw [iterate_succ_apply',follows s room h.le path same]
  simp [signal,machine,coupled,fires s room h,atProbe,bad]

omit s
-- The two clear neighbours are forced on a successful run. If the preceding
-- reading was a mismatch the controller had exactly the same state one step ago.
theorem schedulable_iff (start : f 0 = false) (pos : 0 < T) (last : f T = false)
    (within : ∀ i ∈ P, i < T) :
    Plan f P T (countClear f T) ↔
      (∀ i ∈ P, f (i+1) = false) ∧
      ∃ (R : Type) (fire : R → Prop) (q : ℕ → R),
        (∀ j < T, f (j+1) = true → q (j+1) = q j) ∧
        (∀ j < T, fire (q j) ↔ j ∈ P) := by
  constructor
  · intro h
    refine ⟨fun j hj => (h.clean j hj).2.2, ZMod (countClear f T),mask f P,
      fun j => (countClear f j : ZMod (countClear f T)),?_,fun _ hj => fires h le_rfl hj⟩
    intro j _ hj
    simp [countClear,hj]
  rintro ⟨post,R,fire,q,hold,agree⟩
  refine ⟨pos,last,rfl,fun i hi => ⟨within i hi,?_,post i hi⟩⟩
  cases i with
  | zero => exact start
  | succ j =>
    have lt := within _ hi
    have lt' : j < T := by omega
    by_contra h
    have ht : f (j+1) = true := by cases e : f (j+1) <;> first | rfl | exact (h e).elim
    have a := (agree _ lt).mpr hi
    rw [hold j lt' ht] at a
    exact Bool.false_ne_true ((post j ((agree j lt').mp a)).symm.trans ht)

include s in
theorem first_pass (room : K ≤ M)
    (path : ∀ j < T, U (toggle (j ∈ P) (x j)) = x (j+1))
    (same : ∀ j < T, (x (j+1)).1 = f (j+1)) :
    (∀ j, j+1 < T → signal (mask f P) (K : ZMod M)
      ((machine U f P M)^[j+1] (x 0,0)) = none) ∧
    (machine U f P M)^[T] (x 0,0) = (x T,(K : ZMod M)) ∧
    signal (mask f P) (K : ZMod M) ((machine U f P M)^[T] (x 0,0)) = some true := by
  have ft := same (T-1) (by have := s.positive; omega)
  rw [show T-1+1 = T by have := s.positive; omega] at ft
  refine ⟨?_,?_,?_⟩
  · intro j hj
    rw [follows s room hj.le (fun i hi => path i (by omega)) (fun i hi => same i (by omega))]
    exact quiet s room hj (same j (by omega))
  · rw [follows s room le_rfl path same,s.size]
  · rw [follows s room le_rfl path same]
    exact finish s M ft

include s in
theorem first_fail (room : K ≤ M) (atProbe : t ∈ P)
    (path : ∀ j < t, U (toggle (j ∈ P) (x j)) = x (j+1))
    (same : ∀ j < t, (x (j+1)).1 = f (j+1))
    (bad : (U (toggle True (x t))).1 = true) :
    (∀ j < t, signal (mask f P) (K : ZMod M)
      ((machine U f P M)^[j+1] (x 0,0)) = none) ∧
    signal (mask f P) (K : ZMod M)
      ((machine U f P M)^[t+1] (x 0,0)) = some false := by
  refine ⟨?_,fault s room atProbe path same bad⟩
  intro j hj
  have lt := (s.clean t atProbe).1
  have a : j+1 < T := by omega
  rw [follows s room a.le (fun i hi => path i (by omega)) (fun i hi => same i (by omega))]
  exact quiet s room a (same j hj)

-- The counter itself meets the state bound for a first pass at clear event K.
theorem exact_counter (pos : 0 < K) :
    Nat.card (ZMod K) = K ∧ ∀ j < K,
      (Equiv.addRight (1 : ZMod K))^[j+1] 0 = 0 ↔ j+1 = K := by
  let : NeZero K := ⟨pos.ne'⟩
  have step : ∀ j : ℕ, (Equiv.addRight (1 : ZMod K))^[j] 0 = (j : ZMod K) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [iterate_succ_apply',ih,Equiv.coe_addRight,Nat.cast_succ]
  refine ⟨by rw [Nat.card_eq_fintype_card,ZMod.card],?_⟩
  intro j hj
  rw [step]
  constructor
  · intro eq
    by_contra ne
    have a := congrArg ZMod.val eq
    rw [ZMod.val_natCast_of_lt (show j+1 < K by omega),ZMod.val_zero] at a
    omega
  · intro eq
    rw [eq,ZMod.natCast_self]

-- Any deterministic observer frozen on mismatches and recognising completion
-- from its post-clear state has K distinct states through its first pass.
theorem memory_lower [Fintype Q] (step : Q → Q) (start : Q) (done : Q → Prop)
    (first : ∀ j < K, done (step^[j+1] start) ↔ j+1 = K) :
    K ≤ Fintype.card Q := by
  have ordered : ∀ i j : ℕ, i < j → j < K → step^[i] start ≠ step^[j] start := by
    intro i j lt bound eq
    have shifted := congrArg (step^[K-j]) eq
    rw [← iterate_add_apply,← iterate_add_apply,Nat.sub_add_cancel bound.le] at shifted
    have last := (first (K-1) (by omega)).mpr (by omega)
    rw [show K-1+1 = K by omega,← shifted] at last
    have early := first (K-j+i-1) (by omega)
    rw [show K-j+i-1+1 = K-j+i by omega] at early
    have := early.mp last
    omega
  have inj : Injective (fun i : Fin K => step^[i.val] start) := by
    intro i j eq
    rcases lt_trichotomy i.val j.val with h|h|h
    · exact False.elim (ordered _ _ h j.isLt eq)
    · exact Fin.ext h
    · exact False.elim (ordered _ _ h i.isLt eq.symm)
  simpa using Fintype.card_le_of_injective _ inj

-- If the preparation is also a reading, it cannot be the pass state.
theorem snapshot_lower [Fintype Q] (step : Q → Q) (start : Q) (done : Q → Prop)
    (first : ∀ j ≤ K, done (step^[j] start) ↔ j = K) :
    K+1 ≤ Fintype.card Q := by
  have inj : Injective (fun i : Fin (K+1) => step^[i.val] start) := by
    have ordered : ∀ i j : ℕ, i < j → j ≤ K → step^[i] start ≠ step^[j] start := by
      intro i j lt bound eq
      have shifted := congrArg (step^[K-j]) eq
      rw [← iterate_add_apply,← iterate_add_apply,Nat.sub_add_cancel bound] at shifted
      have last := (first K le_rfl).mpr rfl
      rw [← shifted] at last
      have := (first (K-j+i) (by omega)).mp last
      omega
    intro i j eq
    rcases lt_trichotomy i.val j.val with h|h|h
    · exact False.elim (ordered _ _ h (Nat.le_of_lt_succ j.isLt) eq)
    · exact Fin.ext h
    · exact False.elim (ordered _ _ h (Nat.le_of_lt_succ i.isLt) eq.symm)
  simpa using Fintype.card_le_of_injective _ inj

theorem snapshot_counter (K : ℕ) :
    Nat.card (ZMod (K+1)) = K+1 ∧ ∀ j ≤ K,
      (Equiv.addRight (1 : ZMod (K+1)))^[j] 0 = K ↔ j = K := by
  have step : ∀ j : ℕ, (Equiv.addRight (1 : ZMod (K+1)))^[j] 0 = (j : ZMod (K+1)) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [iterate_succ_apply',ih,Equiv.coe_addRight,Nat.cast_succ]
  refine ⟨(exact_counter (Nat.zero_lt_succ K)).1,?_⟩
  intro j hj
  rw [step]
  constructor
  · intro eq
    have a := congrArg ZMod.val eq
    rwa [ZMod.val_natCast_of_lt (show j < K+1 by omega),
      ZMod.val_natCast_of_lt (Nat.lt_succ_self K)] at a
  · rintro rfl
    rfl

theorem prepared (pos : 0 < K) (clear : (x 0).1 = false) :
    signal (mask f P) (K : ZMod (K+1)) (x 0,0) = none := by
  have h := ((snapshot_counter K).2 0 (Nat.zero_le K)).not.mpr pos.ne
  simp only [iterate_zero_apply] at h
  simp [signal,clear,h]

-- A forward-invariant verdict has no incoming edge from outside in a finite
-- reversible system. Reading the first verdict does not create a permanent latch.
theorem no_latch [Finite Q] (U : Equiv.Perm Q) (done : Q → Prop)
    (hold : ∀ q, done q → done (U q)) (q : Q) : done (U q) ↔ done q := by
  refine ⟨?_,hold q⟩
  intro h
  let a : Subtype done → Subtype done := fun p => ⟨U p.val,hold p.val p.property⟩
  have inj : Injective a := fun _ _ e => Subtype.ext (U.injective (congrArg Subtype.val e))
  obtain ⟨p,hp⟩ := Finite.surjective_of_injective inj (⟨U q,h⟩ : Subtype done)
  have eq : p.val = q := U.injective (congrArg Subtype.val hp)
  exact eq ▸ p.property

end
end DeepThought.RepairObserver
