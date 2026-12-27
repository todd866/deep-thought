import Mathlib

/-! The memory cost of actual and counterfactual futures. There is a
single autonomous tick between preparations. One optional cyclic input
at a lap boundary separates a stored permutation from a replay. -/
namespace DeepThought.OrbitMachine
open Function Finset
open scoped Classical
noncomputable section

variable {K Q B S : Type} {L : ℕ}

-- A cycle with a designated current value. The entries are all different.
abbrev Pointed (K : Type) [Fintype K] :=
  Σ r : Fin (Fintype.card K), (ZMod (r.val+1) ↪ K)

def cost (k : ℕ) := ∑ r : Fin k, k.descFactorial (r.val+1)

section Cycles
variable [Fintype K]

theorem pointed_count : Fintype.card (Pointed K) = cost (Fintype.card K) := by
  simp [Pointed,cost,Fintype.card_sigma,Fintype.card_embedding_eq,ZMod.card]

def future (c : Pointed K) (n : ℕ) : K := c.2 (n : ZMod (c.1.val+1))

theorem returns (c : Pointed K) (n : ℕ) :
    future c n = future c 0 ↔ c.1.val+1 ∣ n := by
  simp only [future,Nat.cast_zero,EmbeddingLike.apply_eq_iff_eq,ZMod.natCast_eq_zero_iff]

theorem unique : Injective (future (K:=K)) := by
  rintro ⟨r,f⟩ ⟨s,g⟩ eq
  have same (n : ℕ) : r.val+1 ∣ n ↔ s.val+1 ∣ n := by
    change (⟨r,f⟩ : Pointed K).1.val+1 ∣ n ↔ (⟨s,g⟩ : Pointed K).1.val+1 ∣ n
    rw [← returns,← returns,eq]
  have e : r = s := Fin.ext (Nat.succ.inj (Nat.dvd_antisymm
    ((same _).mpr (dvd_refl _)) ((same _).mp (dvd_refl _))))
  subst s
  have h : f = g := by
    ext i
    simpa [future] using congrFun eq i.val
  rw [h]

def extend (c : Pointed K) : Equiv.Perm K := (Equiv.addRight 1).viaEmbedding c.2

theorem follows (c : Pointed K) (n : ℕ) :
    (extend c)^[n] (future c 0) = future c n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply',ih]
    simp [extend,future,Equiv.Perm.viaEmbedding_apply]

theorem periodic (p : Equiv.Perm K) (x : K) : 0 < minimalPeriod p x := by
  apply IsPeriodicPt.minimalPeriod_pos (orderOf_pos p)
  change p^[orderOf p] x = x
  rw [← Equiv.Perm.coe_pow,pow_orderOf_eq_one]
  rfl

theorem represents (p : Equiv.Perm K) (x : K) :
    ∃ c : Pointed K, ∀ n, future c n = p^[n] x := by
  have pos := periodic p x
  obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have inj : Injective (fun u : ZMod (t+1) => p^[u.val] x) := by
    intro u v e
    apply ZMod.val_injective
    apply iterate_injOn_Iio_minimalPeriod (f:=p) (x:=x) _ _ e
    · exact ht.symm ▸ u.val_lt
    · exact ht.symm ▸ v.val_lt
  have bound := Fintype.card_le_of_injective _ inj
  rw [ZMod.card] at bound
  refine ⟨⟨⟨t,bound⟩,⟨_,inj⟩⟩,fun n => ?_⟩
  have per := isPeriodicPt_minimalPeriod p x
  rw [ht] at per
  simpa [future,ZMod.val_natCast] using per.iterate_mod_apply n

def index (p : Equiv.Perm K) (x : K) := (represents p x).choose

theorem index_spec (p : Equiv.Perm K) (x : K) (n : ℕ) :
    future (index p x) n = p^[n] x := (represents p x).choose_spec n

def shift (c : Pointed K) : Pointed K := index (extend c) (future c 1)

theorem shifts (c : Pointed K) (n : ℕ) : future (shift c) n = future c (n+1) := by
  unfold shift
  rw [index_spec,← follows c 1,← iterate_add_apply,follows]

theorem shift_injective : Injective (shift (K:=K)) := by
  intro c d e
  apply unique
  funext n
  let t := (c.1.val+1)*(d.1.val+1)
  have pos : 0 < t := by unfold t; positivity
  have back (b : Pointed K) (h : b.1.val+1 ∣ t) : future b (n+t) = future b n := by
    have z := (ZMod.natCast_eq_zero_iff _ _).mpr h
    simp [future,z]
  rw [← back c (dvd_mul_right _ _),← back d (dvd_mul_left _ _)]
  have h := congrArg (fun b => future b (n+t-1)) e
  simpa only [shifts,show n+t-1+1 = n+t by omega] using h

theorem run_cycle (c : Pointed K) (n : ℕ) (t : ℕ) :
    future (shift^[n] c) t = future c (t+n) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply,ih,shifts,Nat.add_assoc]

end Cycles


-- The specification only constrains observations. Competitors need not
-- be reversible, have a separate counter, or revisit their launch state.
structure Machine (K Q B : Type) where
  load : Equiv.Perm K → K → Q
  tick : Q → Q
  lamp : Q → B
  read : Q → K

variable {D : Machine K Q B} {lamp : ZMod L → B}

def atTime (D : Machine K Q B) (p : Equiv.Perm K) (x : K) (n : ℕ) :=
  D.tick^[n] (D.load p x)

def Primitive (lamp : ZMod L → B) : Prop :=
  ∀ i j, (∀ n : ℕ, lamp (i+n) = lamp (j+n)) → i = j

structure Plays (D : Machine K Q B) (lamp : ZMod L → B) : Prop where
  time : ∀ p x n, D.lamp (atTime D p x n) = lamp n
  lap : ∀ p x n, D.read (atTime D p x (n*L)) = p^[n] x

-- The control may be applied j times at a single lap boundary. The
-- same permutation must then process the new value for all future laps.
def Reusable (D : Machine K Q B) (L : ℕ) (turn : Q → Q) (inc : K → K) : Prop :=
  ∀ p x t j n, D.read (D.tick^[n*L] (turn^[j] (atTime D p x (t*L)))) =
    p^[n] (inc^[j] (p^[t] x))

def TransitiveInput (inc : K → K) := ∀ x y, ∃ n, inc^[n] x = y

theorem dial (k : ℕ) [NeZero k] : TransitiveInput (fun x : ZMod k => x+1) := by
  intro x y
  have h (n : ℕ) : (fun z : ZMod k => z+1)^[n] x = x+n := by
    induction n with
    | zero => simp
    | succ n ih => rw [iterate_succ_apply',ih]; simp [add_assoc]
  exact ⟨(y-x).val,by simp [h]⟩

variable {p q : Equiv.Perm K} {x y : K} {i j : Fin L}

theorem later {a b : ℕ} (eq : atTime D p x a = atTime D q y b) (n : ℕ) :
    atTime D p x (a+n) = atTime D q y (b+n) := by
  unfold atTime at *
  rw [Nat.add_comm a,Nat.add_comm b,iterate_add_apply,iterate_add_apply,eq]

theorem phase [NeZero L] (prim : Primitive lamp) (ok : Plays D lamp)
    (eq : atTime D p x i.val = atTime D q y j.val) : i = j := by
  have h : (i.val : ZMod L) = j.val := by
    apply prim
    intro n
    simpa only [ok.time,Nat.cast_add] using congrArg D.lamp (later eq n)
  exact Fin.ext (by simpa [ZMod.val_natCast,Nat.mod_eq_of_lt i.isLt,
    Nat.mod_eq_of_lt j.isLt] using congrArg ZMod.val h)

theorem next_lap (eq : atTime D p x i.val = atTime D q y i.val) (n : ℕ) :
    atTime D p x ((n+1)*L) = atTime D q y ((n+1)*L) := by
  have le : i.val ≤ (n+1)*L := by rw [Nat.add_mul,one_mul]; omega
  simpa only [Nat.add_sub_of_le le] using later eq ((n+1)*L-i.val)

section Lower
variable [Fintype K] [Fintype Q] [NeZero L]

theorem replay_min (prim : Primitive lamp) (ok : Plays D lamp) :
    L * cost (Fintype.card K) ≤ Fintype.card Q := by
  let f := fun u : Fin L × Pointed K =>
    atTime D (extend u.2) (future u.2 0) u.1.val
  have inj : Injective f := by
    rintro ⟨i,c⟩ ⟨j,d⟩ eq
    change atTime D (extend c) (future c 0) i.val =
      atTime D (extend d) (future d 0) j.val at eq
    obtain rfl := phase prim ok eq
    suffices c = d by rw [this]
    apply shift_injective
    apply unique
    funext n
    simpa only [shifts,ok.lap,follows] using congrArg D.read (next_lap eq n)
  simpa only [Fintype.card_prod,Fintype.card_fin,pointed_count] using
    Fintype.card_le_of_injective f inj

omit [Fintype K] [Fintype Q] [NeZero L] in
theorem identify {turn : Q → Q} {inc : K → K}
    (reach : TransitiveInput inc) (use : Reusable D L turn inc)
    (eq : atTime D p x L = atTime D q y L) : p = q ∧ x = y := by
  have reads (a n : ℕ) : p^[n] (inc^[a] (p x)) = q^[n] (inc^[a] (q y)) := by
    have u := use p x 1 a n
    have v := use q y 1 a n
    simp only [one_mul,iterate_one] at u v
    rw [eq] at u
    exact u.symm.trans v
  have same : p x = q y := reads 0 0
  have e : p = q := by
    ext z
    obtain ⟨a,ha⟩ := reach (p x) z
    have g := reads a 1
    rw [← same,ha] at g
    exact g
  subst q
  exact ⟨rfl,p.injective same⟩

theorem reusable_min {turn : Q → Q} {inc : K → K}
    (prim : Primitive lamp) (ok : Plays D lamp) (reach : TransitiveInput inc)
    (use : Reusable D L turn inc) :
    L * ((Fintype.card K).factorial * Fintype.card K) ≤ Fintype.card Q := by
  let f := fun u : Fin L × Equiv.Perm K × K => atTime D u.2.1 u.2.2 u.1.val
  have inj : Injective f := by
    rintro ⟨i,p,x⟩ ⟨j,q,y⟩ eq
    change atTime D p x i.val = atTime D q y j.val at eq
    obtain rfl := phase prim ok eq
    have atL : atTime D p x L = atTime D q y L := by
      simpa using next_lap eq 0
    obtain ⟨rfl,rfl⟩ := identify reach use atL
    rfl
  simpa only [Fintype.card_prod,Fintype.card_fin,Fintype.card_perm] using
    Fintype.card_le_of_injective f inj

end Lower


-- A clock with L positions serves as its own program counter.
def step (L : ℕ) (f : S → S) (z : ZMod L × S) : ZMod L × S :=
  (z.1+1,if z.1+1 = 0 then f z.2 else z.2)

theorem step_injective {f : S → S} (hf : Injective f) :
    Injective (step L f) := by
  rintro ⟨u,x⟩ ⟨v,y⟩ e
  have eq : u = v := add_right_cancel (congrArg Prod.fst e : u+1 = v+1)
  subst v
  by_cases b : u+1 = 0
  · have h : f x = f y := by simpa [step,b] using e
    rw [hf h]
  · simpa [step,b] using e

theorem step_iterate [NeZero L] (f : S → S) (x : S) (n : ℕ) :
    (step L f)^[n] (0,x) = ((n : ZMod L), f^[n/L] x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply',ih,Nat.succ_div]
    have zero : (n : ZMod L)+1 = 0 ↔ L ∣ n+1 := by
      rw [← Nat.cast_succ,ZMod.natCast_eq_zero_iff]
    by_cases h : L ∣ n+1
    · simp [step,h,zero,iterate_succ_apply']
    · simp [step,h,zero]

theorem steps [NeZero L] (f : S → S) (x : S) (n : ℕ) :
    (step L f)^[n*L] (0,x) = (0, f^[n] x) := by
  rw [step_iterate,Nat.mul_div_cancel _ (Nat.pos_of_ne_zero (NeZero.ne L))]
  simp

theorem pulse [NeZero L] : Primitive (fun z : ZMod L => z = 0) := by
  intro i j h
  have z : j+ -i = 0 := by simpa using h (-i).val
  exact (sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using z : j-i = 0)).symm

section Attain
variable [Fintype K] [NeZero L]

def replay (K : Type) [Fintype K] (lamp : ZMod L → B) :
    Machine K (ZMod L × Pointed K) B where
  load p x := (0,index p x)
  tick := step L shift
  read r := future r.2 0
  lamp r := lamp r.1

theorem replay_plays (lamp : ZMod L → B) : Plays (replay K lamp) lamp := by
  constructor
  · intro p x n
    simp [replay,atTime,step_iterate]
  · intro p x n
    change future (((step L shift)^[n*L] (0,index p x)).2) 0 = _
    rw [steps]
    simp [run_cycle,index_spec]

theorem replay_size :
    Fintype.card (ZMod L × Pointed K) = L * cost (Fintype.card K) := by
  rw [Fintype.card_prod,ZMod.card,pointed_count]

theorem replay_bijective : Bijective (replay K lamp).tick :=
  Finite.injective_iff_bijective.mp (step_injective shift_injective)

def applyProgram (z : Equiv.Perm K × K) := (z.1,z.1 z.2)

omit [Fintype K] in
theorem apply_injective : Injective (applyProgram (K:=K)) := by
  rintro ⟨p,x⟩ ⟨q,y⟩ e
  have eq : p = q := congrArg Prod.fst e
  subst q
  have xy : x = y := p.injective (congrArg Prod.snd e)
  rw [xy]

omit [Fintype K] in
theorem applying (p : Equiv.Perm K) (x : K) (n : ℕ) :
    applyProgram^[n] (p,x) = (p,p^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply',ih,iterate_succ_apply']; rfl

abbrev Full (L : ℕ) (K : Type) := ZMod L × Equiv.Perm K × K

def stored (K : Type) (lamp : ZMod L → B) : Machine K (Full L K) B where
  load p x := (0,p,x)
  tick := step L applyProgram
  read r := r.2.2
  lamp r := lamp r.1

omit [Fintype K] in
theorem stored_lap (lamp : ZMod L → B) (p : Equiv.Perm K) (x : K) (n : ℕ) :
    atTime (stored K lamp) p x (n*L) = (0,p,p^[n] x) := by
  exact (steps _ (p,x) n).trans (by rw [applying])

omit [Fintype K] in
theorem stored_plays (lamp : ZMod L → B) : Plays (stored K lamp) lamp := by
  constructor
  · intro p x n
    simp [stored,atTime,step_iterate]
  · intro p x n
    rw [stored_lap]
    rfl

def adjust (inc : K → K) (z : Full L K) : Full L K := (z.1,z.2.1,inc z.2.2)

omit [Fintype K] [NeZero L] in
theorem adjusting (inc : K → K) (p : Equiv.Perm K) (x : K) (n : ℕ) :
    (adjust inc)^[n] ((0 : ZMod L),p,x) = (0,p,inc^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply',ih,iterate_succ_apply']; rfl

omit [Fintype K] in
theorem stored_reusable (lamp : ZMod L → B) (inc : K → K) :
    Reusable (stored K lamp) L (adjust inc) inc := by
  intro p x t j n
  rw [stored_lap,adjusting]
  change ((step L applyProgram)^[n*L] (0,p,inc^[j] (p^[t] x))).2.2 = _
  rw [steps,applying]

theorem stored_size :
    Fintype.card (Full L K) = L * ((Fintype.card K).factorial * Fintype.card K) := by
  rw [Fintype.card_prod,ZMod.card,Fintype.card_prod,Fintype.card_perm]

theorem stored_bijective : Bijective (stored K lamp).tick :=
  Finite.injective_iff_bijective.mp (step_injective apply_injective)

theorem dial_bijective (inc : Equiv.Perm K) : Bijective (adjust (L:=L) inc) := by
  apply Finite.injective_iff_bijective.mp
  rintro ⟨i,p,x⟩ ⟨j,q,y⟩ h
  simpa [adjust] using h

end Attain


-- A static bank of routes drives a concrete machine one step at a time.
-- On its reachable subset the machine holds the actual intermediate value.
-- At a boundary the program is unchanged and only the input has advanced.
section Routing
variable [NeZero L]

def prefixState (f : ZMod L → S → S) (x : S) : ℕ → S
  | 0 => x
  | n+1 => f n (prefixState f x n)

omit [NeZero L] in
theorem prefix_injective (f : ZMod L → S → S) (hf : ∀ i, Injective (f i))
    (n : ℕ) : Injective (fun x => prefixState f x n) := by
  induction n with
  | zero => exact injective_id
  | succ n ih => exact (hf _).comp ih

abbrev Bank (L : ℕ) (K S : Type) := Equiv.Perm K → ZMod L → S → S

def active (bank : Bank L K S) (home : K → S) (z : Full L K) :
    ZMod L × Equiv.Perm K × S :=
  (z.1,z.2.1,prefixState (bank z.2.1) (home z.2.2) z.1.val)

def drive (bank : Bank L K S) (r : ZMod L × Equiv.Perm K × S) :
    ZMod L × Equiv.Perm K × S :=
  (r.1+1,r.2.1,bank r.2.1 r.1 r.2.2)

omit [NeZero L] in
theorem active_injective {bank : Bank L K S} {home : K → S}
    (gates : ∀ p i, Injective (bank p i)) (input : Injective home) :
    Injective (active bank home) := by
  rintro ⟨i,p,x⟩ ⟨j,q,y⟩ h
  have a : i = j := congrArg Prod.fst h
  have b : p = q := congrArg (fun r => r.2.1) h
  subst j q
  have e : x = y := input (prefix_injective _ (gates p) i.val
    (show prefixState (bank p) (home x) i.val = prefixState (bank p) (home y) i.val from
      congrArg (fun r => r.2.2) h))
  rw [e]

theorem wrap_or_next (i : ZMod L) :
    (i+1 = 0 ∧ i.val+1 = L) ∨ (i+1 ≠ 0 ∧ (i+1).val = i.val+1) := by
  have v := i.val_lt
  have cast : ((i.val+1 : ℕ) : ZMod L) = i+1 := by simp
  by_cases e : i.val+1 = L
  · exact Or.inl ⟨by rw [← cast,e,ZMod.natCast_self],e⟩
  have h : i.val+1 < L := by omega
  have a : (i+1).val = i.val+1 := by rw [← cast,ZMod.val_natCast,Nat.mod_eq_of_lt h]
  exact Or.inr ⟨fun eq => by rw [eq,ZMod.val_zero] at a; omega,a⟩

theorem routed {bank : Bank L K S} {home : K → S}
    (law : ∀ p x, prefixState (bank p) (home x) L = home (p x)) :
    Semiconj (active bank home) (step L applyProgram) (drive bank) := by
  rintro ⟨i,p,x⟩
  have e : prefixState (bank p) (home x) (i.val+1) =
      bank p i (prefixState (bank p) (home x) i.val) := by
    rw [prefixState,ZMod.natCast_zmod_val]
  rcases wrap_or_next i with ⟨h,w⟩|⟨h,w⟩
  · rw [w,law] at e
    simp [active,step,drive,h,applyProgram,prefixState,e]
  · simp [active,step,drive,h,w,e]

theorem routed_laps {bank : Bank L K S} {home : K → S}
    (law : ∀ p x, prefixState (bank p) (home x) L = home (p x))
    (p : Equiv.Perm K) (x : K) (n : ℕ) :
    (drive bank)^[n*L] (0,p,home x) = (0,p,home (p^[n] x)) := by
  have e := (routed law).iterate_right (n*L) (0,p,x)
  rw [steps,applying] at e
  simpa [active,prefixState] using e.symm

theorem routed_count [Fintype K] {bank : Bank L K S} {home : K → S}
    (gates : ∀ p i, Injective (bank p i)) (input : Injective home) :
    Nat.card (Set.range (active bank home)) =
      L * ((Fintype.card K).factorial * Fintype.card K) := by
  rw [← Nat.card_congr (Equiv.ofInjective _ (active_injective gates input)),
      Nat.card_eq_fintype_card,stored_size]

end Routing

end
end DeepThought.OrbitMachine
