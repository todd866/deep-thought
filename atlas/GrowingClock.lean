import Mathlib

namespace DeepThought.GrowingClock

structure State where
  length : ℕ
  hot : Bool
  signal : Bool

-- Leak is a retained label evaluated on the very same edge in either direction.
def gate (C : ℕ) (leak : ℕ → Bool) : State → State
  | ⟨n,true,x⟩ =>
    if n < C then
      if leak (n+1) then ⟨n+1,false,x⟩
      else if x then ⟨n,true,x⟩ else ⟨n+1,false,true⟩
    else ⟨n,true,x⟩
  | ⟨0,false,x⟩ => ⟨0,false,x⟩
  | ⟨n+1,false,x⟩ =>
    if n < C then
      if leak (n+1) then ⟨n,true,x⟩
      else if x then ⟨n,true,false⟩ else ⟨n+1,false,x⟩
    else ⟨n+1,false,x⟩

theorem inverse (C : ℕ) (l : ℕ → Bool) (s : State) :
    gate C l (gate C l s) = s := by
  rcases s with ⟨n,h,x⟩
  cases h
  · cases n with
    | zero => rfl
    | succ n =>
      by_cases t : n < C <;> cases v : l (n+1) <;> cases x <;> simp [gate,t,v]
  · by_cases t : n < C <;> cases v : l (n+1) <;> cases x <;> simp [gate,t,v]

theorem energy (C : ℕ) (l : ℕ → Bool) (s : State) :
    (gate C l s).length + (gate C l s).hot.toNat = s.length + s.hot.toNat := by
  rcases s with ⟨n,h,x⟩
  cases h <;> cases n <;> simp only [gate] <;> split_ifs <;> simp

def lane (a : Bool) (b : Bool × Bool) := if a then b.2 else b.1

def mask : List (Bool × (Bool × Bool)) → Bool
  | [] => false
  | (a,b)::xs => lane a b ^^ mask xs

theorem matched (d : Bool) (w : List (Bool × (Bool × Bool))) :
    ((d ^^ mask w) ^^ mask w) = d := by simp

theorem exposed (d p a : Bool) (b : Bool × Bool) (w : List (Bool × (Bool × Bool))) :
    ((d ^^ mask ((a,b)::w)) ^^ mask ((p,b)::w)) =
      if a = p then d else d ^^ b.1 ^^ b.2 := by
  obtain ⟨u,v⟩ := b
  cases a <;> cases p <;> cases u <;> cases v <;> cases d <;>
    simp only [mask, lane] <;> cases mask w <;> rfl

-- Exactly the same input can have two successors depending on the old phase.
theorem feedback (y : Bool) (u : ℕ → Bool) (h : u 2 = false) :
    (gate 2 u ⟨1,true, (false ^^ (false ^^ y))⟩).length =
      if y then 1 else 2 := by cases y <;> simp [gate,h]

def a (r : ℚ) := (1+r)/5
def b (r : ℚ) := 3*(1+r)/10
def u (r : ℚ) := (3+r)/10
def d (r : ℚ) := (3+9*r)/20

theorem moves (r : ℚ) :
    a r = 2/5 * (r + (1-r)/2) ∧ b r = 3/5 * (r + (1-r)/2) ∧
    u r = 2/5 * (r + (1-r)*3/4) ∧ d r = 3/5 * (r + (1-r)/4) ∧
    a r = (2/3) * b r := by
  unfold a b u d
  refine ⟨?_,?_,?_,?_,?_⟩ <;> ring

def mean (r t R : ℚ) := a t + (1-b r)*R
def win (r t R s : ℚ) := s * mean r t R / (1+R*s)

theorem continue_eq (r t R s : ℚ) (den : 0 < 1+R*s) :
    a t*s + (1-b r-a t*s)*(R*s/(1+R*s)) = win r t R s := by
  unfold win mean
  rw [eq_div_iff den.ne', add_mul, mul_assoc (1-b r-a t*s), div_mul_cancel₀ _ den.ne']
  ring

theorem ratios (r t : ℚ) (hr : 0 ≤ r) (ht : r ≤ t) (cap : r ≤ 1/41) :
    37/20 ≤ u t / d r ∧ 2/3 ≤ a t / b r ∧ 69/100 ≤ 1-b r ∧ 1/5 ≤ a t := by
  unfold u d a b
  have hb : 0 < 3*(1+r)/10 := by linarith
  have hd : 0 < (3+9*r)/20 := by linarith
  rw [le_div_iff₀ hd, le_div_iff₀ hb]
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem chance (r t R s c : ℚ) (hs : 1/40 ≤ s) (hr : 0 ≤ R)
    (ha : 1/5 ≤ a t) (hb : 69/100 ≤ 1-b r)
    (margin : c*40 ≤ 1/5 + (69/100-c)*R) (hc : 0 ≤ c) :
    c ≤ win r t R s := by
  have sp : 0 < s := by linarith
  have key : c*40 ≤ mean r t R - c*R := by
    unfold mean
    nlinarith [mul_le_mul_of_nonneg_right hb hr]
  unfold win
  rw [le_div_iff₀ (by positivity : 0 < 1+R*s)]
  nlinarith [mul_le_mul_of_nonneg_left key sp.le, mul_le_mul_of_nonneg_left hs hc]

theorem reach (r t s : ℚ) (hr : 0 ≤ r) (ht : r ≤ t)
    (cap : r ≤ 1/41) (hs : 1/40 ≤ s) :
    1/40 ≤ (win r t (u t / d r) s + win r t (a t / b r) s) / 2 := by
  obtain ⟨g,e,hb,ha⟩ := ratios r t hr ht cap
  have x := chance r t (u t / d r) s (7/200) hs (by linarith) ha hb
    (by linarith) (by norm_num)
  have y := chance r t (a t / b r) s (2/125) hs (by linarith) ha hb
    (by linarith) (by norm_num)
  linarith

theorem mature (R s : ℚ) (hr : 2/3 ≤ R) (hs : 1/40 ≤ s) :
    1/61 ≤ R*s/(1+R*s) := by
  have h : 1/60 ≤ R*s := by nlinarith
  rw [le_div_iff₀ (by linarith : 0 < 1+R*s)]
  linarith

def leak (y : ℚ) := y / (1+y)
def branch (r : ℚ) := (mean r r (u r / d r) + mean r r (a r / b r)) / 2

theorem drift_polynomial (r : ℚ) (hr : 0 ≤ r) :
    (branch r - 1) * (30*(1+3*r)) = 4 - 50*r + 6*r^2 := by
  have hb : 0 < 1+r := by linarith
  have hd : 0 < 3+9*r := by linarith
  unfold branch mean u d a b
  field_simp
  ring

theorem scaled_boundary (y : ℚ) (hy : 0 ≤ y) :
    (4 - 50*leak y + 6*(leak y)^2)*(1+y)^2 = 4 - 42*y - 40*y^2 := by
  unfold leak
  have h : 0 < 1+y := by linarith
  field_simp
  ring

theorem replay_balance (r : ℚ) (x : ℚ) :
    x * a r = (x * (2/3)) * b r := by
  rw [(moves r).2.2.2.2]
  ring

theorem replay_mean (r t : ℚ) (hr : 0 ≤ r) :
    mean r t (a t / b r) = a t / b r := by
  have hb : 0 < b r := by unfold b; linarith
  unfold mean
  rw [eq_div_iff hb.ne', add_mul, mul_assoc, div_mul_cancel₀ _ hb.ne']
  ring

theorem local_current (r t : ℚ)
    (low : 1/161 ≤ r) (gap : t-r ≤ 1/8000) :
    1/1000 ≤ 3/5 * r - 2/5 * t := by linarith

theorem from_progress {H M C J dn : ℚ} (height : -M ≤ dn)
    (paid : C = dn + J) (typical : H/2000 ≤ J) :
    H/2000 - M ≤ C := by linarith

theorem assembly_cost (writes pushes selected target : ℚ)
    (push : writes / 5 ≤ pushes) (birth : pushes / 40 ≤ selected)
    (limit : selected ≤ target) :
    writes ≤ 200*target := by linarith

theorem load_lower (y : ℚ) (h : 1/160 ≤ y) : 1/161 ≤ leak y := by
  unfold leak
  rw [le_div_iff₀ (by linarith : 0 < 1+y)]
  linarith

theorem safety_constant : (4:ℚ) * (60/61)^150 < 17/50 := by norm_num

theorem orbit_budget (k : ℕ) (hk : 28 ≤ k) :
    2000 * (3^k + 200*k) ≤ 4^k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ,pow_succ]
    omega

-- Summing per-level return counts gives the product law, even when
-- the direction of a link influences returns from that level.
theorem occupation {visits offspring : ℕ → ℚ}
    (initial : visits 0 = 1)
    (next : ∀ j, visits (j+1) = visits j * offspring j) (n : ℕ) :
    visits n = ∏ j ∈ Finset.range n, offspring j := by
  induction n with
  | zero => simp [initial]
  | succ n ih => rw [next,ih,Finset.prod_range_succ]

theorem local_counts (dp up firstUp firstDown returns pushes : ℚ)
    (h : 0 < dp) (wait : dp * returns = 1-firstDown)
    (births : pushes = firstUp + up*returns) :
    returns = (1-firstDown)/dp ∧ pushes = firstUp + (1-firstDown)*(up/dp) := by
  have e : returns = (1-firstDown)/dp := by
    rw [eq_div_iff h.ne',mul_comm,wait]
  refine ⟨e, ?_⟩
  rw [births,e]
  ring

-- Metatime. A marked encounter has an arbitrary finite interval of
-- reversible internal changes before the next one. Above the permitted
-- height we fix unused states, so the map is total on X × ℕ.
section Refinement
variable {X : Type*} (f : Equiv.Perm X) (wait : X → ℕ)

def forward (p : X × ℕ) : X × ℕ :=
  if p.2 < wait p.1 then (p.1, p.2+1)
  else if p.2 = wait p.1 then (f p.1, 0) else p

def backward (p : X × ℕ) : X × ℕ :=
  if p.2 = 0 then (f.symm p.1, wait (f.symm p.1))
  else if p.2 ≤ wait p.1 then (p.1, p.2-1) else p

theorem refinement_inverse :
    Function.LeftInverse (backward f wait) (forward f wait) ∧
    Function.RightInverse (backward f wait) (forward f wait) := by
  constructor
  · rintro ⟨x,i⟩
    rcases lt_trichotomy i (wait x) with h|h|h
    · simp [forward, backward, h, show i+1 ≤ wait x by omega]
    · subst i
      simp [forward, backward]
    · simp [forward, backward, h.not_gt, h.ne', h.not_ge, show i ≠ 0 by omega]
  · rintro ⟨x,i⟩
    by_cases h : i = 0
    · subst i
      simp [forward, backward]
    by_cases k : i ≤ wait x
    · simp [backward, forward, h, k, show i-1 < wait x by omega, show i-1+1=i by omega]
    · simp [backward, forward, h, k, show ¬ i < wait x by omega, show i ≠ wait x by omega]

theorem inside (x : X) (j : ℕ) (hj : j ≤ wait x) :
    (forward f wait)^[j] (x,0) = (x,j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    simp [forward, show j < wait x by omega]

theorem next_mark (x : X) :
    (forward f wait)^[wait x+1] (x,0) = (f x,0) := by
  rw [Function.iterate_succ_apply', inside f wait x _ le_rfl]
  simp [forward]

theorem readout_criterion {T Y : Type*} (clock : X → T) (view : X → Y) :
    (∀ t : Set.range clock, ∃! y, ∀ x, clock x = t.val → view x = y) ↔
    (∀ a b, clock a = clock b → view a = view b) := by
  constructor
  · intro h a b hab
    obtain ⟨y,hy,_⟩ := h ⟨clock b,b,rfl⟩
    exact (hy a hab).trans (hy b rfl).symm
  · rintro h ⟨_,a,rfl⟩
    exact ⟨view a, fun b hb => h b a hb, fun _ hy => (hy a rfl).symm⟩

end Refinement

-- Equal amplitudes in every block. False and true encode opposite phases.
abbrev Block := Bool × Bool × Bool
def turnA : Equiv.Perm Block where
  toFun v := (!v.2.1, v.1, v.2.2)
  invFun v := (v.2.1, !v.1, v.2.2)
  left_inv := by intro v; simp
  right_inv := by intro v; simp

def turnB : Equiv.Perm Block where
  toFun v := (v.1, !v.2.2, v.2.1)
  invFun v := (v.1, v.2.2, !v.2.1)
  left_inv := by intro v; simp
  right_inv := by intro v; simp

def geometry (v : Block) : Block :=
  (v.1 ^^ v.2.1, v.2.1 ^^ v.2.2, v.1 ^^ v.2.2)

def seed : Block := (false,false,false)

theorem silent_change :
    geometry seed ≠ geometry (turnA seed) ∧
    geometry (turnA seed) ≠ geometry (turnB (turnA seed)) ∧
    geometry seed ≠ geometry (turnB seed) ∧
    geometry (turnB seed) ≠ geometry (turnA (turnB seed)) := by decide

theorem orientation_changes_write (bit : Bool) :
    (bit ^^ (geometry (turnB (turnA seed))).2.2) ≠
    (bit ^^ (geometry (turnA (turnB seed))).2.2) := by cases bit <;> decide

def onBlocks (r : Equiv.Perm Block) : Equiv.Perm (ℕ → Block) where
  toFun z i := r (z i)
  invFun z i := r.symm (z i)
  left_inv := by intro z; funext i; simp
  right_inv := by intro z; funext i; simp

theorem all_blocks (i : ℕ) :
    (geometry (onBlocks turnB (onBlocks turnA (fun _ => seed)) i)).2.2 = true ∧
    (geometry (onBlocks turnA (onBlocks turnB (fun _ => seed)) i)).2.2 = false := by
  exact ⟨rfl,rfl⟩

-- Each block contains its own retained choice of route. A single fixed
-- permutation of the whole system includes the two hidden stages and a write.
structure Packet where
  route : ℕ → Bool
  field : ℕ → Block
  record : ℕ → Bool

def turnFor (stage route : Bool) : Equiv.Perm Block :=
  if stage = route then turnB else turnA

def internal (stage : Bool) : Equiv.Perm Packet where
  toFun p := {p with field := fun i => turnFor stage (p.route i) (p.field i)}
  invFun p := {p with field := fun i => (turnFor stage (p.route i)).symm (p.field i)}
  left_inv := by intro p; simp
  right_inv := by intro p; simp

def writeBit (p : Packet) : Packet :=
  {p with record := fun i => p.record i ^^ (geometry (p.field i)).2.2}

theorem undo_write (p : Packet) : writeBit (writeBit p) = p := by
  simp [writeBit]

inductive Stage | first | second | mark

def move : Stage × Packet → Stage × Packet
  | (.first,p) => (.second,internal false p)
  | (.second,p) => (.mark,internal true p)
  | (.mark,p) => (.first,writeBit p)

def undo : Stage × Packet → Stage × Packet
  | (.first,p) => (.mark,writeBit p)
  | (.second,p) => (.first,(internal false).symm p)
  | (.mark,p) => (.second,(internal true).symm p)

theorem full_inverse :
    Function.LeftInverse undo move ∧ Function.RightInverse undo move := by
  constructor <;> rintro ⟨stage,p⟩ <;> cases stage <;> simp [move,undo,undo_write]

def start (c b : ℕ → Bool) := Packet.mk c (fun _ => seed) b

theorem before_write (c b : ℕ → Bool) :
    (move (.first,start c b)).2.record = b ∧
    (move (move (.first,start c b))).2.record = b := ⟨rfl,rfl⟩

theorem between_ticks (c b : ℕ → Bool) (i : ℕ) :
    let p := start c b
    let q := (move (.first,p)).2
    let r := (move (.second,q)).2
    geometry (p.field i) ≠ geometry (q.field i) ∧
    geometry (q.field i) ≠ geometry (r.field i) ∧
    (move (.mark,r)).2.record i = (b i ^^ c i) := by
  simp only [start,move,internal,Equiv.coe_fn_mk,writeBit]
  cases c i <;> cases b i <;> decide

theorem all_next_records (b target : ℕ → Bool) :
    ∃ c : ℕ → Bool, (move^[3] (.first,start c b)).2.record = target := by
  refine ⟨fun i => b i ^^ target i, ?_⟩
  funext i
  exact (between_ticks (fun j => b j ^^ target j) b i).2.2.trans (by simp)

-- A wiring is a bijection from n labelled inlets to n labelled outlets.
-- Rank is supplied. The realisation need not be a local motion of strands.
section Wiring
open Nat

noncomputable def decode (n : ℕ) : ZMod n.factorial ≃ Equiv.Perm (Fin n) := by
  letI : NeZero n.factorial := ⟨Nat.factorial_ne_zero n⟩
  apply Fintype.equivOfCardEq
  rw [ZMod.card, Fintype.card_perm, Fintype.card_fin]

def sweep (n : ℕ) : Equiv.Perm (ZMod n.factorial) :=
  Equiv.addRight 1

theorem phase_after (n j : ℕ) (x : ZMod n.factorial) :
    (sweep n)^[j] x = x + (j : ZMod n.factorial) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    simp [sweep, add_assoc]

theorem all_wirings (n : ℕ) (x : ZMod n.factorial) (p : Equiv.Perm (Fin n)) :
    ∃ j < n.factorial, decode n ((sweep n)^[j] x) = p := by
  let _ : NeZero n.factorial := ⟨Nat.factorial_ne_zero n⟩
  let d := (decode n).symm p - x
  refine ⟨d.val, ZMod.val_lt d, ?_⟩
  rw [phase_after, ZMod.natCast_zmod_val]
  simp [d]

theorem hidden_sweep (n q : ℕ) (x : ZMod n.factorial) :
    (sweep n)^[q * n.factorial] x = x := by
  rw [phase_after, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]

theorem distinct_before_return (n i j : ℕ) (x : ZMod n.factorial)
    (hi : i < n.factorial) (hj : j < n.factorial)
    (e : decode n ((sweep n)^[i] x) = decode n ((sweep n)^[j] x)) : i = j := by
  let _ : NeZero n.factorial := ⟨Nat.factorial_ne_zero n⟩
  rw [phase_after, phase_after] at e
  have h := congrArg ZMod.val (add_left_cancel ((decode n).injective e))
  simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using h

-- A cycle visits each state at a given bank. Different banks can
-- turn simultaneously. We make no joint transitivity claim.
def banks : Equiv.Perm ((n : ℕ) → ZMod n.factorial) where
  toFun z n := sweep n (z n)
  invFun z n := (sweep n).symm (z n)
  left_inv := by intro z; funext n; simp
  right_inv := by intro z; funext n; simp

theorem each_bank (z : (n : ℕ) → ZMod n.factorial) (n j : ℕ) :
    (banks^[j] z) n = (sweep n)^[j] (z n) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' (sweep n)]
    change sweep n ((banks^[j] z) n) = _
    rw [ih]

theorem missed_pattern (trajectory : ℕ → ℕ → Bool) :
    ∃ target : ℕ → Bool, ∀ j, trajectory j ≠ target := by
  refine ⟨fun i => !(trajectory i i), ?_⟩
  intro j h
  have e := congrFun h j
  change trajectory j j = !(trajectory j j) at e
  cases hj : trajectory j j <;> simp [hj] at e

end Wiring

section Ports
open Nat
abbrev WiringMap := Equiv.Perm ℕ

def applyFinite {n : ℕ} (p : Equiv.Perm (Fin n)) (i : ℕ) : ℕ :=
  if hi : i < n then (p ⟨i,hi⟩).val else i

theorem inverse_finite {n : ℕ} (p : Equiv.Perm (Fin n)) (i : ℕ) :
    applyFinite p.symm (applyFinite p i) = i := by
  by_cases hi : i < n
  · simp [applyFinite,hi,(p ⟨i,hi⟩).isLt]
  · simp [applyFinite,hi]

def finitePort {n : ℕ} (p : Equiv.Perm (Fin n)) : WiringMap where
  toFun := applyFinite p
  invFun := applyFinite p.symm
  left_inv := inverse_finite p
  right_inv := inverse_finite p.symm

noncomputable def fromPair (u : ℕ × ℕ) : WiringMap :=
  finitePort (decode u.1 (u.2 : ℕ))

noncomputable def menu : ℕ → WiringMap
  | 0 => 1
  | j+1 => fromPair (unpair j)

noncomputable def ports (m : ℤ) : WiringMap := menu (m.natAbs.factorization 2)

theorem odd_mark (j : ℕ) : ports (↑(2*j+1 : ℕ)) = 1 := by
  have h : ¬ 2 ∣ 2*j+1 := by omega
  unfold ports
  rw [Int.natAbs_natCast, Nat.factorization_eq_zero_of_not_dvd h, menu]

theorem recurrent_ports (n : ℕ) (p : Equiv.Perm (Fin n)) :
    ∃ k : ℕ, 0 < k ∧ ∀ j : ℕ,
      ports (↑(2^k*(2*j+1) : ℕ)) = finitePort p := by
  let _ : NeZero n.factorial := ⟨Nat.factorial_ne_zero n⟩
  let d := (decode n).symm p
  let k := pair n d.val + 1
  refine ⟨k, Nat.succ_pos _, ?_⟩
  intro j
  have h : ¬ 2 ∣ 2*j+1 := by omega
  have hk : (2^k*(2*j+1) : ℕ).factorization 2 = k := by
    rw [Nat.factorization_mul (by positivity) (by omega), Nat.prime_two.factorization_pow]
    simp [Nat.factorization_eq_zero_of_not_dvd h]
  unfold ports
  rw [Int.natAbs_natCast, hk]
  dsimp only [k]
  rw [menu, unpair_pair]
  change finitePort (decode n (d.val : ZMod n.factorial)) = _
  rw [ZMod.natCast_zmod_val]
  simp [d]

noncomputable def reconnect : Equiv.Perm (ℤ × WiringMap) where
  toFun s := (s.1+1, ports (s.1+1) * ((ports s.1)⁻¹ * s.2))
  invFun s := (s.1-1, ports (s.1-1) * ((ports s.1)⁻¹ * s.2))
  left_inv := by intro s; simp
  right_inv := by intro s; simp

theorem along_route (j : ℕ) (w : WiringMap) :
    reconnect^[j] (0,w) = ((j : ℤ), ports j * w) := by
  induction j with
  | zero => simp [ports,menu]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    simp [reconnect]

theorem fixed_at_marks (j : ℕ) (w : WiringMap) :
    (reconnect^[2*j+1] (0,w)).2 = w := by
  rw [along_route, odd_mark, one_mul]

theorem wiring_excursions (n : ℕ) (p : Equiv.Perm (Fin n)) (w : WiringMap) :
    ∃ k : ℕ, 0 < k ∧ ∀ j : ℕ,
      (reconnect^[2^k*(2*j+1)] (0,w)).2 = finitePort p * w := by
  obtain ⟨k,hk,h⟩ := recurrent_ports n p
  refine ⟨k,hk,fun j => ?_⟩
  rw [along_route, h]

end Ports

end DeepThought.GrowingClock
