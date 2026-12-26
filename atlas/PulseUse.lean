import PulseTrain

/-! The exact observable capacity of the phase memory under one fixed reader. -/
namespace DeepThought.PulseUse
open ExchangePulse PulseWake PulseEcho PulseEnds PulseRelay PulseTrain
open scoped Classical
noncomputable section

variable {V E W : Type} {inc : V → E → Prop} {L D : ℕ} {d : E → ℕ}
variable (i j : E) (p : Pair inc) (k : Fin (L+1)) (m : Code L)

def weight (r : Fin 3) : ℤ := if r = 0 then 1 else if r = 1 then -1 else 0
def score : Packet → ℤ
  | (some a,some b) => compareEnds a b
  | _ => 0

theorem separate : Function.Injective weight := by
  intro x y
  revert x y
  decide

theorem local_weight (r : Fin 3) (a : Symbol × Symbol) :
    score (load a (store r a.1)) = weight r * compareEnds a.1 a.2 := by
  revert r a
  decide

theorem quiet (r : Fin 3) (a : Symbol) : score (store r a) = 0 := by
  unfold store
  split_ifs <;> rfl

def raw (t : ℕ) := sample i j ((dynamics inc)^[t] p)
def signal (t : ℕ) := weight (m (slot L t)) * raw i j p t

theorem first (t : ℕ) (ht : t ≤ L) :
    readAt k ((relay i j inc L)^[t+(k.val+1)] (p,image i p m)) = signal i j p m t := by
  change score (((relay i j inc L)^[t+(k.val+1)] (p,image i p m)).2 k) = _
  rw [first_pass i j _ t k.val ht (by omega)]
  dsimp only [image]
  rw [show L-(L-t) = t by omega]
  exact local_weight (m (slot L t)) (ends i j ((dynamics inc)^[t] p))

theorem second (periodic : (dynamics inc)^[L+1] p = p) (t : ℕ) (ht : t ≤ L) :
    readAt k ((relay i j inc L)^[(t+(k.val+1))+(L+1)] (p,image i p m)) = 0 := by
  rw [Function.iterate_add_apply]
  change score _ = _
  rw [first_pass i j _ t k.val ht (by omega),source,lap]
  dsimp only
  rw [periodic,show L-(L-t) = t by omega,load_twice]
  exact quiet _ _

theorem block_count (periodic : (dynamics inc)^[L+1] p = p) :
    PulseRelay.count (relay i j inc L) (readAt k) (p,image i p m) ((L+1)+(L+1)) =
      ∑ t ∈ Finset.range (L+1), signal i j p m t := by
  have e := PulseRelay.reset i j (p,image i p m) periodic
  rw [← count_shift _ _ _ _ e (k.val+1),count_add]
  have zero : PulseRelay.count (relay i j inc L) (readAt k)
      ((relay i j inc L)^[L+1] ((relay i j inc L)^[k.val+1] (p,image i p m))) (L+1) = 0 := by
    apply Finset.sum_eq_zero
    intro t ht
    rw [← Function.iterate_add_apply,← Function.iterate_add_apply,
      show t+(L+1)+(k.val+1) = t+(k.val+1)+(L+1) by omega]
    exact second i j p k m periodic t (Nat.le_of_lt_succ (Finset.mem_range.mp ht))
  rw [zero,add_zero]
  apply Finset.sum_congr rfl
  intro t ht
  rw [← Function.iterate_add_apply]
  exact first i j p k m t (Nat.le_of_lt_succ (Finset.mem_range.mp ht))

theorem run (P : Equiv.Perm W) (periodic : (dynamics inc)^[L+1] p = p) (n : ℕ) (w : W) :
    (motor P (relay i j inc L) (readAt k))^[((L+1)+(L+1))*n] ((p,image i p m),w) =
      ((p,image i p m),(P ^ ((∑ t ∈ Finset.range (L+1), signal i j p m t) * (n : ℤ))) w) := by
  rw [run_laps P _ _ _ w _ n (PulseRelay.reset i j (p,image i p m) periodic),
    block_count i j p k m periodic]

-- Only the clock phases at which the ordinary comparator fires can matter.
def activeTimes (N : ℕ) := (Finset.range N).filter (fun t => raw i j p t ≠ 0)

theorem outbound (b : E → Bool) (h : Corridor inc d D) (hd : 0 < D)
    (hi : d i = 0) (hj : d j = D) (t : ℕ) (ht : t ≤ travel D) :
    raw i j (scene inc d b 0) t = 0 ∨
      raw i j (scene inc d b 0) t = polarity (b i) (b j) := by
  unfold raw
  rw [crossing b h t ht]
  by_cases z : t = 0
  · exact Or.inr (z.symm ▸ at_start b i j hd hi hj inc)
  by_cases e : t = 3
  · rw [e,at_three b i j hd hi hj]
    split <;> simp
  exact Or.inl (silent b i j hi inc t z e)

theorem round_sign (b : E → Bool) (h : Corridor inc d D) (hd : 0 < D)
    (hi : d i = 0) (hj : d j = D) (t : ℕ) (ht : t ≤ 2*travel D) :
    raw i j (scene inc d b 0) t = 0 ∨
      raw i j (scene inc d b 0) t = polarity (b i) (b j) := by
  by_cases early : t ≤ travel D
  · exact outbound i j b h hd hi hj t early
  let c := reverseBits d (both D d b)
  have neg : polarity (c i) (c j) = -polarity (b i) (b j) := by
    cases a : b i <;> cases e : b j <;>
      simp [c,reverseBits,both,opposite,toggle,colour,polarity,hi,hj,hd.ne',a,e]
  have a := mirror ((dynamics inc)^[t] (scene inc d b 0)) (2*travel D-t)
  rw [← Function.iterate_add_apply,show 2*travel D-t+t = 2*travel D by omega,
    round_trip b h,flip_origin] at a
  have e := outbound i j c h hd hi hj (2*travel D-t) (by omega)
  rw [neg] at e
  unfold raw at *
  unfold c at e
  rw [a,odd_sample] at e
  omega

theorem whole_sign (b : E → Bool) (h : Corridor inc d D) (hd : 0 < D)
    (hi : d i = 0) (hj : d j = D) (t : ℕ) (ht : t < 4*travel D) :
    raw i j (scene inc d b 0) t = 0 ∨
      raw i j (scene inc d b 0) t = polarity (b i) (b j) := by
  by_cases early : t ≤ 2*travel D
  · exact round_sign i j b h hd hi hj t early
  have keep : polarity (both D d b i) (both D d b j) = polarity (b i) (b j) := by
    cases a : b i <;> cases e : b j <;>
      simp [both,opposite,toggle,colour,polarity,hi,hj,hd.ne',a,e]
  have e := round_sign i j (both D d b) h hd hi hj (t-2*travel D) (by omega)
  rw [keep] at e
  unfold raw
  rw [show t = t-2*travel D+2*travel D by omega,Function.iterate_add_apply,round_trip b h]
  exact e

theorem active_count (b : E → Bool) (h : Corridor inc d D) (hd : 0 < D)
    (hi : d i = 0) (hj : d j = D) :
    (activeTimes i j (scene inc d b 0) (4*travel D)).card = if D = 1 then 2 else 6 := by
  let x := scene inc d b 0
  let A := activeTimes i j x (4*travel D)
  have e : (∑ _ ∈ A, polarity (b i) (b j)) =
      PulseRelay.count (dynamics inc) (sample i j) x (4*travel D) := by
    unfold A activeTimes
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro t ht
    change (if raw i j x t ≠ 0 then _ else _) = raw i j x t
    split
    · exact ((whole_sign i j b h hd hi hj t (Finset.mem_range.mp ht)).resolve_left (by assumption)).symm
    · simp_all only [ne_eq,not_not]
  rw [Finset.sum_const,nsmul_eq_mul,sample_count i j b h hd hi hj] at e
  have nz : polarity (b i) (b j) ≠ 0 := by unfold polarity; split <;> decide
  have eq := mul_right_cancel₀ nz e
  change A.card = _
  unfold gain at eq
  split_ifs at * <;> omega

-- Begin at the first arrival of the playback block. Time zero is fixed
-- by the writing protocol, rather than chosen separately for each word.
def future (t : ℕ) :=
  readAt k ((relay i j inc L)^[t+(k.val+1)] (p,image i p m))

theorem repeats (periodic : (dynamics inc)^[L+1] p = p) (t : ℕ) :
    future i j p k m (t+((L+1)+(L+1))) = future i j p k m t := by
  unfold future
  rw [show t+(L+1+(L+1))+(k.val+1) = t+(k.val+1)+(L+1+(L+1)) by omega,
    Function.iterate_add_apply _ (t+(k.val+1)) ((L+1)+(L+1)),
    PulseRelay.reset i j (p,image i p m) periodic]

theorem same_future (periodic : (dynamics inc)^[L+1] p = p) (v : Code L) :
    future i j p k m = future i j p k v ↔
    ∀ t ∈ activeTimes i j p (L+1), m (slot L t) = v (slot L t) := by
  constructor
  · intro e t ht
    obtain ⟨bound,nz⟩ := Finset.mem_filter.mp ht
    have lt := Nat.le_of_lt_succ (Finset.mem_range.mp bound)
    have a := congrFun e t
    unfold future at a
    rw [first i j p k m t lt,first i j p k v t lt] at a
    exact separate (mul_right_cancel₀ nz a)
  · intro eq
    funext t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      by_cases early : t ≤ L
      · unfold future
        rw [first i j p k m t early,first i j p k v t early]
        unfold signal
        by_cases nz : raw i j p t ≠ 0
        · rw [eq t (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),nz⟩)]
        · simp [not_ne_iff.mp nz]
      by_cases mid : t < (L+1)+(L+1)
      · unfold future
        rw [show t+(k.val+1) = (t-(L+1)+(k.val+1))+(L+1) by omega,
          second i j p k m periodic _ (by omega),second i j p k v periodic _ (by omega)]
      have hlt : t-((L+1)+(L+1)) < t := by omega
      rw [show t = t-((L+1)+(L+1))+((L+1)+(L+1)) by omega,
        repeats _ _ _ _ _ periodic,repeats _ _ _ _ _ periodic]
      exact ih _ hlt

def expand (L : ℕ) (q : ↥(activeTimes i j p (L+1)) → Fin 3) : Code L :=
  fun a => if h : L-a.val ∈ activeTimes i j p (L+1) then q ⟨L-a.val,h⟩ else 0

theorem picked (q : ↥(activeTimes i j p (L+1)) → Fin 3) (t : ↥(activeTimes i j p (L+1))) :
    expand i j p L q (slot L t.val) = q t := by
  have le := Finset.mem_range.mp (Finset.mem_filter.mp t.property).1
  have eq : L-(slot L t.val).val = t.val := by dsimp [slot]; omega
  unfold expand
  split
  · congr 1
    exact Subtype.ext eq
  · exact False.elim (by rename_i ne; exact ne (eq.symm ▸ t.property))

theorem observable_count (periodic : (dynamics inc)^[L+1] p = p) :
    Nat.card (Set.range (future i j p k)) = 3^(activeTimes i j p (L+1)).card := by
  let observe := fun q => future i j p k (expand i j p L q)
  have inj : Function.Injective observe := by
    intro a b e
    funext t
    have f := (same_future i j p k _ periodic _).mp e t.val t.property
    rwa [picked i j p a t,picked i j p b t] at f
  have eq : Set.range (future i j p k) = Set.range observe := by
    ext f
    constructor
    · rintro ⟨v,rfl⟩
      let q := fun t : ↥(activeTimes i j p (L+1)) => v (slot L t.val)
      refine ⟨q,(same_future i j p k _ periodic _).mpr ?_⟩
      exact fun t ht => picked i j p q ⟨t,ht⟩
    · rintro ⟨q,rfl⟩
      exact ⟨expand i j p L q,rfl⟩
  rw [eq,← Nat.card_congr (Equiv.ofInjective observe inj),Nat.card_eq_fintype_card]
  simp

-- Playback starts after the two writing laps and the propagation delay.
-- No command can reach the tap in the preceding partial lap because the
-- far wire is empty and at least one far packet is needed.
abbrev Burst (L : ℕ) := {w : Train // gone (shift^[(L+1)+(L+1)] w)}

def playback (v : Burst L) (t : ℕ) :=
  readAt k (((tick i j inc L)^[t+(k.val+1)+((L+1)+(L+1))] (v.val,p,clean L)).2)

theorem response (present : ∃ v, inc v i) (periodic : (dynamics inc)^[L+1] p = p) (v : Burst L) :
    playback i j p k v = future i j p k (traceCode L v.val) := by
  have e := write_block i j p v.val present periodic (0 : Code L)
  rw [vacant,zero_add] at e
  have q : gone (((tick i j inc L)^[(L+1)+(L+1)] (v.val,p,clean L)).1) := by
    rw [channel]
    exact v.property
  funext t
  unfold playback future
  rw [Function.iterate_add_apply _ (t+(k.val+1)) ((L+1)+(L+1)),after i j _ q,e]

theorem schedules (present : ∃ v, inc v i) (periodic : (dynamics inc)^[L+1] p = p) :
    Nat.card (Set.range (playback i j p k)) = 3^(activeTimes i j p (L+1)).card := by
  have eq : Set.range (playback i j p k) = Set.range (future i j p k) := by
    ext f
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨_,(response i j p k present periodic v).symm⟩
    · rintro ⟨a,rfl⟩
      refine ⟨⟨pulses a,departed a⟩,?_⟩
      rw [response i j p k present periodic]
      dsimp only
      rw [records]
  rw [eq,observable_count i j p k periodic]

theorem exact_capacity (b : E → Bool) (h : Corridor inc d D) (hd : 0 < D)
    (hi : d i = 0) (hj : d j = D) (sized : L+1 = 4*travel D) :
    Nat.card (Set.range (playback i j (scene inc d b 0) k)) = if D = 1 then 9 else 729 := by
  have e : (dynamics inc)^[L+1] (scene inc d b 0) = scene inc d b 0 := sized.symm ▸ returns b h
  rw [schedules i j _ k (h.outwards.present i) e,sized,active_count i j b h hd hi hj]
  split <;> decide

-- Translate a fibre to any other by adding the difference of two representatives.
-- The range times one fibre is therefore in bijection with the whole code space.
theorem invisible_count (periodic : (dynamics inc)^[L+1] p = p) :
    Nat.card {v : Code L // future i j p k v = future i j p k m} =
      3^((L+1)-(activeTimes i j p (L+1)).card) := by
  let F := future i j p k
  let H := {v : Code L // F v = F m}
  let pick : Set.range F → Code L := fun y => Classical.choose y.property
  have selected (y : Set.range F) : F (pick y) = y.val := Classical.choose_spec y.property
  let join : Set.range F × H → Code L := fun z => pick z.1 + (z.2.val - m)
  have proj (z : Set.range F × H) : F (join z) = z.1.val := by
    rw [← selected z.1]
    refine (same_future i j p k _ periodic _).mpr ?_
    intro t ht
    have e := (same_future i j p k _ periodic _).mp z.2.property t ht
    simp [join,e]
  have bij : Function.Bijective join := by
    constructor
    · rintro ⟨a,x⟩ ⟨b,y⟩ h
      have ab : a = b := Subtype.ext ((proj (a,x)).symm.trans ((congrArg F h).trans (proj (b,y))))
      subst b
      have xy : x = y := Subtype.ext (sub_left_inj.mp (add_left_cancel h))
      rw [xy]
    · intro x
      let a : Set.range F := ⟨F x,x,rfl⟩
      have e : F (x - pick a + m) = F m := by
        apply (same_future i j p k _ periodic _).mpr
        intro t ht
        have eq := (same_future i j p k (pick a) periodic x).mp (selected a) t ht
        simp [eq]
      refine ⟨(a,⟨_,e⟩),?_⟩
      change pick a + (x - pick a + m - m) = x
      abel
  have size := Nat.card_congr (Equiv.ofBijective join bij)
  rw [Nat.card_prod] at size
  have all : Nat.card (Code L) = 3^(L+1) := by rw [Nat.card_eq_fintype_card]; simp [Code]
  rw [all,show Nat.card (Set.range F) = _ from observable_count i j p k periodic] at size
  have le : (activeTimes i j p (L+1)).card ≤ L+1 := by
    unfold activeTimes
    exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
  apply Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 3) (activeTimes i j p (L+1)).card)
  rw [← pow_add,Nat.add_sub_of_le le]
  exact size

-- A common further writing block acts by translation. Equivalence of
-- the subsequent quiet schedules survives every such intervention.
theorem rewrite_iff (periodic : (dynamics inc)^[L+1] p = p) (v : Code L) (w : Train) :
    future i j p k (m + traceCode L w) = future i j p k (v + traceCode L w) ↔
      future i j p k m = future i j p k v := by
  rw [same_future i j p k _ periodic,same_future i j p k m periodic]
  simp only [Pi.add_apply,add_right_cancel_iff]

end
end DeepThought.PulseUse
