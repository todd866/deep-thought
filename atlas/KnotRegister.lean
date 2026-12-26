import atlas.KnotRecovery

namespace DeepThought.KnotRegister
open Finset Function RecordKnot RecordKnot.Site KnotRecovery

-- The later B reading is the parity of the initial field in a ball.
def signal (x : Field) (t : ℕ) := ((step^[t]) (x,x)).2 root

theorem ball_read (x : Field) (n : ℕ) :
    bit (signal x n) = ∑ v ∈ sites n, bit (x v) := by
  have a := recover n ((step.symm^[n+1]) (x,x))
  rw [unwind,symmetric,iterate_succ_apply' step] at a
  change decode n (x,x) = bit (signal x n) at a
  rw [← a]
  apply sum_congr rfl
  intro v _
  simp [tap]

-- One pivot per shell suffices to prescribe a complete infinite signal.
-- This is an existence statement about initial fields, without any drive.
noncomputable def pivot (k : ℕ) : Site := (at_depth k).choose

theorem pivot_depth (k : ℕ) : depth (pivot k) = k := (at_depth k).choose_spec

def delta (u : ℕ → Bool) : ℕ → Bool
  | 0 => u 0
  | n+1 => xor (u n) (u (n+1))

noncomputable def initialise (u : ℕ → Bool) : Field :=
  fun v => if v = pivot (depth v) then delta u (depth v) else false

theorem ring_delta (u : ℕ → Bool) (n : ℕ) :
    (∑ v ∈ ringAt n, bit (initialise u v)) = bit (delta u (n+1)) := by
  have mem : pivot (n+1) ∈ ringAt n := (ring_spec _ _).mpr (pivot_depth _)
  rw [sum_eq_single_of_mem _ mem]
  · simp [initialise,pivot_depth]
  · intro v hv h
    simp [initialise,(ring_spec n v).mp hv,h,bit]

theorem realise_stream (u : ℕ → Bool) : signal (initialise u) = u := by
  funext n
  have a : (∑ v ∈ sites n, bit (initialise u v)) = bit (u n) := by
    induction n with
    | zero =>
      have e : pivot 0 = root := by
        have h := pivot_depth 0
        cases k : pivot 0 with
        | root => rfl
        | branch i w => rw [k,depth] at h; omega
      simp [sites,initialise,depth,e,delta]
    | succ n ih => rw [radial_split,ih,ring_delta,delta,bit_xor,← add_assoc,twice,zero_add]
  rw [← ball_read] at a
  cases e : signal (initialise u) n <;> cases d : u n <;> simp [bit,e,d] at *

variable {C M : Type*}

-- A passive transducer. Each label acts by a fixed permutation.
abbrev Cue (C : Type*) := Bool → Bool → C

def run (c : Cue C) (U : C → Equiv.Perm M) (m : M) (u : ℕ → Bool) : ℕ → M
  | 0 => m
  | t+1 => U (c (u t) (u (t+1))) (run c U m u t)

def port (z : World) := z.2 root

def joint (c : Cue C) (U : C → Equiv.Perm M) : Equiv.Perm (World × M) where
  toFun p := (step p.1,U (c (port p.1) (port (step p.1))) p.2)
  invFun p := (step.symm p.1,(U (c (port (step.symm p.1)) (port p.1))).symm p.2)
  left_inv p := by simp
  right_inv p := by simp

theorem autonomous (c : Cue C) (U : C → Equiv.Perm M) (m : M) (x : Field) (t : ℕ) :
    ((joint c U)^[t]) ((x,x),m) = ((step^[t]) (x,x),run c U m (signal x) t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [iterate_succ_apply',ih,run]
    simp only [signal,iterate_succ_apply' step t,joint,port,Equiv.coe_fn_mk]

-- No timestamp or external write signal in the upper bound.
def informs (c : Cue C) := ∃ f : C → Bool, ∀ a b, f (c a b) = xor a b

def gate (f : C → Bool) (l : C) : Equiv.Perm Bool where
  toFun m := xor m (f l)
  invFun m := xor m (f l)
  left_inv m := by simp
  right_inv m := by simp

theorem holds (c : Cue C) (f : C → Bool) (h : ∀ a b, f (c a b) = xor a b)
    (u : ℕ → Bool) (t : ℕ) : xor (run c (gate f) false u t) (u t) = u 0 := by
  induction t with
  | zero => simp [run]
  | succ t ih =>
    rw [run]
    change xor (xor _ (f (c (u t) (u (t+1))))) (u (t+1)) = _
    rw [h,← Bool.xor_assoc]
    simpa using ih

-- Failure to recognize change means some nontrivial edge has the
-- same label as a self-loop at one of its endpoints.
theorem ambiguity (c : Cue C) (bad : ¬ informs c) :
    ∃ i j k, i ≠ j ∧ c i j = c k k := by
  classical
  by_contra! h
  apply bad
  refine ⟨fun l => if l = c false false ∨ l = c true true then false else true,?_⟩
  intro i j
  by_cases e : i = j
  · subst j
    cases i <;> simp
  · have a := h i j false e
    have b := h i j true e
    cases i <;> cases j <;> simp_all

theorem rewind [Fintype M] (a b : Equiv.Perm M) (m : M) :
    ∃ p : ℕ, 0 < p ∧ (a^[p]) m = m ∧ (b^[p]) m = m := by
  refine ⟨orderOf a * orderOf b,Nat.mul_pos (orderOf_pos _) (orderOf_pos _),?_,?_⟩
  · rw [Equiv.Perm.iterate_eq_pow,pow_mul,pow_orderOf_eq_one,one_pow]
    rfl
  · rw [Nat.mul_comm,Equiv.Perm.iterate_eq_pow,pow_mul,pow_orderOf_eq_one,one_pow]
    rfl

theorem repeat_label (c : Cue C) (U : C → Equiv.Perm M) (m : M) (u : ℕ → Bool) (l : C)
    (p : ℕ) (h : ∀ t < p, c (u t) (u (t+1)) = l) :
    run c U m u p = ((U l)^[p]) m := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [run,iterate_succ_apply',h p (Nat.lt_succ_self p),ih (fun t ht => h t (by omega))]

def dwell (i j k : Bool) (p t : ℕ) : Bool :=
  if t = 0 then i else if t < p then k else j

theorem dwell_label (c : Cue C) (i j k : Bool) (e : i ≠ j) (same : c i j = c k k)
    (p t : ℕ) (ht : t < p) :
    c (dwell i j k p t) (dwell i j k p (t+1)) = c k k := by
  have a : c i k = c k k ∧ c k j = c k k := by
    cases i <;> cases j <;> cases k <;> simp_all
  simp only [dwell,ht,ite_true,Nat.succ_ne_zero,ite_false]
  split_ifs <;> simp [same,a.1,a.2]

-- Both fields used below are eventually zero away from the root.
-- Once they agree at the port and the memories have met, even an
-- unbounded future movie at that port cannot recover the first bit.
def sameTail (c : Cue C) (U : C → Equiv.Perm M) (m : M) (x y : Field) (p : ℕ) :=
  ∀ t ≥ p, signal x t = signal y t ∧ run c U m (signal x) t = run c U m (signal y) t

theorem collision [Fintype M] (c : Cue C) (bad : ¬ informs c)
    (U : C → Equiv.Perm M) (m : M) :
    ∃ x y : Field, x root ≠ y root ∧ ∃ p, sameTail c U m x y p := by
  obtain ⟨i,j,k,e,same⟩ := ambiguity c bad
  obtain ⟨p,hp,a,b⟩ := rewind (U (c k k)) (U (c j j)) m
  let u := dwell i j k p
  let v : ℕ → Bool := fun _ => j
  have m1 := (repeat_label c U m u (c k k) p (dwell_label c i j k e same p)).trans a
  have m2 := (repeat_label c U m v (c j j) p (fun _ _ => rfl)).trans b
  refine ⟨initialise u,initialise v,?_,p,?_⟩
  · change signal (initialise u) 0 ≠ signal (initialise v) 0
    rw [realise_stream,realise_stream]
    exact e
  · unfold sameTail
    rw [realise_stream,realise_stream]
    have end_eq (t : ℕ) (ht : p ≤ t) : u t = v t := by
      simp [u,v,dwell,show t ≠ 0 by omega,not_lt.mpr ht]
    intro t ht
    refine ⟨end_eq t ht,?_⟩
    induction t, ht using Nat.le_induction with
    | base => exact m1.trans m2.symm
    | succ t ht ih => rw [run,run,ih,end_eq t ht,end_eq (t+1) (by omega)]

-- Allow a different decoder at every observation age, and access to
-- both the current port and the entire register at all future ages.
def readable (c : Cue C) (U : C → Equiv.Perm M) (m : M) :=
  ∀ x y : Field, ∀ p, sameTail c U m x y p → x root = y root

theorem criterion (c : Cue C) :
    informs c ↔ ∃ (M : Type) (_ : Fintype M) (U : C → Equiv.Perm M) (m : M), readable c U m := by
  constructor
  · rintro ⟨f,h⟩
    refine ⟨Bool,inferInstance,gate f,false,?_⟩
    intro x y p eq
    obtain ⟨a,b⟩ := eq p le_rfl
    have e := holds c f h (signal x) p
    rw [a,b,holds c f h (signal y) p] at e
    exact e.symm
  · rintro ⟨M,inst,U,m,d⟩
    by_contra bad
    obtain ⟨x,y,e,p,a⟩ := collision c bad U m
    exact e (d x y p a)

-- Hold a realised signal fixed after any chosen prefix. A finite
-- permutation register must return along this continuation.
def freeze (u : ℕ → Bool) (t k : ℕ) := u (min k t)

theorem prefix_run (c : Cue C) (U : C → Equiv.Perm M) (m : M) (u : ℕ → Bool)
    (t n : ℕ) (hn : n ≤ t) : run c U m (freeze u t) n = run c U m u n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run,run,ih (by omega)]
    simp only [freeze,min_eq_left hn,min_eq_left (show n ≤ t by omega)]

theorem padding (c : Cue C) (U : C → Equiv.Perm M) (m : M) (u : ℕ → Bool)
    (t k : ℕ) : run c U m (freeze u t) (t+k) =
      ((U (c (u t) (u t)))^[k]) (run c U m u t) := by
  induction k with
  | zero => exact prefix_run c U m u t t le_rfl
  | succ k ih =>
    rw [← Nat.add_assoc,run,ih,iterate_succ_apply']
    simp [freeze,min_eq_right (show t ≤ t+k+1 by omega)]

def stable (c : Cue C) (U : C → Equiv.Perm M) (m : M) (D : M → Bool → Bool) :=
  ∃ N, ∀ x : Field, ∀ t ≥ N, D (run c U m (signal x) t) (signal x t) = x root

theorem no_wait [Fintype M] (c : Cue C) (U : C → Equiv.Perm M) (m : M)
    (D : M → Bool → Bool) (h : stable c U m D) (u : ℕ → Bool) (t : ℕ) :
    D (run c U m u t) (u t) = u 0 := by
  obtain ⟨N,good⟩ := h
  let g := U (c (u t) (u t))
  let k := orderOf g * N
  have a : N ≤ k := Nat.le_mul_of_pos_left N (orderOf_pos g)
  have e := good (initialise (freeze u t)) (t+k) (by omega)
  change D _ _ = signal (initialise (freeze u t)) 0 at e
  rw [realise_stream,padding] at e
  have ret : g^[k] (run c U m u t) = run c U m u t := by
    unfold k
    rw [Equiv.Perm.iterate_eq_pow,pow_mul,pow_orderOf_eq_one,one_pow]
    rfl
  rw [ret] at e
  simpa [freeze] using e

-- Memory alone cannot sustain the answer, even with a long warm-up.
theorem no_standalone [Fintype M] (c : Cue C) (U : C → Equiv.Perm M) (m : M)
    (D : M → Bool) : ¬ stable c U m (fun a _ => D a) := by
  intro h
  have a : D m = true := no_wait c U m _ h (fun _ => true) 0
  have b : D m = false := no_wait c U m _ h (fun _ => false) 0
  rw [a] at b
  contradiction

theorem binary_unique (c : Cue C) (U : C → Equiv.Perm Bool) (m : Bool)
    (D : Bool → Bool → Bool) (h : stable c U m D) :
    (∀ a b, D a b = xor (xor a m) b) ∧
    (∀ i j a, U (c i j) a = xor a (xor i j)) := by
  have base (b : Bool) : D m b = b := no_wait c U m D h (fun _ => b) 0
  have once (i j : Bool) : D (U (c i j) m) j = i :=
    no_wait c U m D h (fun k => if k = 0 then i else j) 1
  have other (b : Bool) : D (!m) b = !b := by
    have e := once (!b) b
    have neq : U (c (!b) b) m ≠ m := by
      intro a
      rw [a,base] at e
      cases b <;> contradiction
    have a : U (c (!b) b) m = !m := by
      cases k : U (c (!b) b) m <;> cases l : m <;> simp_all
    rwa [a] at e
  have decode_rule (a b : Bool) : D a b = xor (xor a m) b := by
    rcases show a = m ∨ a = !m by cases a <;> cases m <;> decide with eq|eq
    · simp [eq,base]
    · rw [eq,other]; cases m <;> cases b <;> rfl
  refine ⟨decode_rule,?_⟩
  intro i j a
  have e := once i j
  rw [decode_rule] at e
  have calc_rule (v w i j : Bool) (p : xor (xor v w) j = i) :
      v = xor w (xor i j) := by revert v w i j; decide
  have start := calc_rule _ _ _ _ e
  rcases show a = m ∨ a = !m by cases a <;> cases m <;> decide with eq|eq
  · rw [eq,start]
  · rw [eq]
    have ne : U (c i j) (!m) ≠ xor m (xor i j) := by
      rw [← start]
      exact (U (c i j)).injective.ne (by cases m <;> decide)
    have flip (v w z : Bool) (p : v ≠ xor w z) : v = xor (!w) z := by
      revert v w z; decide
    exact flip _ _ _ ne

-- In the minimal reader a local change of coordinates exposes the
-- conserved quantity. The extra degree of freedom then stands still.
def frame : Equiv.Perm (World × Bool) where
  toFun p := (p.1,xor p.2 (port p.1))
  invFun p := (p.1,xor p.2 (port p.1))
  left_inv p := by simp
  right_inv p := by simp

theorem conserved (c : Cue C) (U : C → Equiv.Perm Bool) (m : Bool)
    (D : Bool → Bool → Bool) (h : stable c U m D) (p : World × Bool) :
    frame (joint c U p) = (step p.1,(frame p).2) := by
  change (step p.1,xor (U (c (port p.1) (port (step p.1))) p.2) (port (step p.1))) =
    (step p.1,xor p.2 (port p.1))
  rw [(binary_unique c U m D h).2,← Bool.xor_assoc]
  simp

theorem repeat_or_change : informs (fun a b => xor a b) :=
  ⟨id,fun _ _ => rfl⟩

theorem one_endpoint (g : Bool → C) :
    ¬informs (fun a _ => g a) ∧ ¬informs (fun _ b => g b) := by
  constructor
  · rintro ⟨f,h⟩
    have e := (h false false).symm.trans (h false true)
    contradiction
  · rintro ⟨f,h⟩
    have e := (h false false).symm.trans (h true false)
    contradiction

-- A general obstruction. A genuine switch has one initial visible
-- value and a different, permanent value at every strictly later step.
-- The initial states need not be identical or even share a target.
variable {X Y : Type*}

def switches (F : Equiv.Perm X) (D : X → Y) (x : X) :=
  D x ≠ D (F x) ∧ ∀ n : ℕ, D ((F^[n+1]) x) = D (F x)

theorem past_switch (F : Equiv.Perm X) (D : X → Y) {x : X}
    (h : switches F D x) (n : ℕ) : ¬ switches F D ((F^[n+1]) x) := by
  intro later
  apply later.1
  rw [h.2 n,← iterate_succ_apply' F (n+1),h.2 (n+1)]

theorem hidden_age (F : Equiv.Perm X) (D : X → Y) {x y : X}
    (a : switches F D x) (b : switches F D y) {n k : ℕ}
    (eq : (F^[n]) x = (F^[k]) y) : n = k ∧ x = y := by
  have before {p q : ℕ} {u v : X} (s : switches F D u) (t : switches F D v)
      (e : (F^[p]) u = (F^[q]) v) (lt : p < q) : False := by
    have c : u = (F^[q-p-1+1]) v := by
      apply F.injective.iterate p
      rw [← iterate_add_apply,show p+(q-p-1+1) = q by omega]
      exact e
    exact past_switch F D t _ (c ▸ s)
  have h := le_antisymm (not_lt.mp (before b a eq.symm)) (not_lt.mp (before a b eq))
  subst k
  exact ⟨rfl,F.injective.iterate n eq⟩

-- Add an autonomous controller. Only the current controller sensor and
-- the old source bit drive the one-bit cell. The source and controller
-- are unaffected, and the total update remains a permutation.
def device (F : Equiv.Perm X) (obs : X → C) (G : C → Bool → Equiv.Perm Bool)
    (a : Bool) : Equiv.Perm (X × Bool) where
  toFun p := (F p.1,G (obs p.1) a p.2)
  invFun p := (F.symm p.1,(G (obs (F.symm p.1)) a).symm p.2)
  left_inv p := by simp
  right_inv p := by simp

def writes (F : Equiv.Perm X) (S : Set X) (obs : X → C)
    (G : C → Bool → Equiv.Perm Bool) :=
  ∀ w ∈ S, ∀ x : Field, ∀ n : ℕ,
    run (fun a _ => a) (device F obs G) (w,false) (signal x) (n+1) =
      ((F^[n+1]) w,x root)

def separated (F : Equiv.Perm X) (S : Set X) (obs : X → C) :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ n : ℕ, obs a ≠ obs ((F^[n+1]) b)

theorem must_separate (F : Equiv.Perm X) (S : Set X) (obs : X → C)
    (G : C → Bool → Equiv.Perm Bool) (h : writes F S obs G) : separated F S obs := by
  intro a ha b hb n eq
  have const : signal full = fun _ => true := by
    funext k
    rw [signal,full_fixed]
    rfl
  have start := congrArg Prod.snd (h a ha full 0)
  have late := h b hb full (n+1)
  rw [run,h b hb full n,const] at late
  have l := congrArg Prod.snd late
  change G (obs a) true false = true at start
  change G (obs ((F^[n+1]) b)) true true = true at l
  rw [eq] at start
  have e := (G _ true).injective (start.trans l.symm)
  contradiction

def capture (f : C → Bool) (l : C) (a : Bool) := gate (fun b => f l && b) a

theorem write_once (F : Equiv.Perm X) (S : Set X) (obs : X → C)
    (f : C → Bool) (start : ∀ a ∈ S, f (obs a) = true)
    (stop : ∀ a ∈ S, ∀ n : ℕ, f (obs ((F^[n+1]) a)) = false) :
    writes F S obs (capture f) := by
  intro w hw x n
  induction n with
  | zero =>
    change (F w,xor false (f (obs w) && x root)) = (F w,x root)
    simp [start w hw]
  | succ n ih =>
    rw [run,ih,iterate_succ_apply' F (n+1)]
    change (_,xor (x root) (f (obs ((F^[n+1]) w)) && signal x (n+1))) = _
    rw [stop w hw n]
    simp

theorem write_criterion (F : Equiv.Perm X) (S : Set X) (obs : X → C) :
    (∃ G, writes F S obs G) ↔ separated F S obs := by
  classical
  constructor
  · rintro ⟨G,h⟩
    exact must_separate _ _ _ _ h
  · intro h
    let f := fun l => decide (l ∈ obs '' S)
    refine ⟨capture f,write_once F S obs f ?_ ?_⟩
    · exact fun a ha => decide_eq_true (Set.mem_image_of_mem _ ha)
    · intro b hb n
      apply decide_eq_false
      rintro ⟨a,ha,eq⟩
      exact h a ha b hb n eq

-- One fixed local sensor on the earlier expanding tree supplies the
-- trigger. The tree is a separate, specifically prepared controller.
def neighbour (z : World) := z.2 (branch 0 [])

theorem tree_write : writes step {seed} neighbour (capture Bool.not) := by
  apply write_once
  · rintro w (rfl : w = seed)
    rfl
  · rintro w (rfl : w = seed) n
    rw [layers]
    simp [neighbour,ball,depth]

-- A symmetric version uses the same site at both ends of the update.
-- A dark endpoint enables the gate. The data bit B at the old end
-- equals A at the new end, so reversing and swapping leaves it intact.
def lightOn (z : World) := seen z (branch 0 [])
def closed (z : World) := lightOn z && lightOn (step z)

theorem swap_light (z : World) : lightOn z.swap = lightOn z :=
  Bool.or_comm _ _

theorem closed_reverse (z : World) : closed (step z).swap = closed z := by
  have e : step (step z).swap = z.swap := by rw [← mirror,Equiv.apply_symm_apply]
  rw [closed,e,swap_light,swap_light,closed,Bool.and_comm]

theorem two_end_write : writes step {seed} closed (capture Bool.not) := by
  apply write_once
  · rintro w (rfl : w = seed)
    rfl
  · rintro w (rfl : w = seed) n
    unfold closed lightOn
    rw [← iterate_succ_apply' step (n+1),forward,forward]
    simp [ball,depth]

abbrev Machine := World × World × Bool
def machine : Equiv.Perm Machine :=
  joint (fun a _ => a) (device step closed (capture Bool.not))

def reverse (p : Machine) : Machine := (p.1.swap,p.2.1.swap,p.2.2)

theorem reverse_twice (p : Machine) : reverse (reverse p) = p := rfl

theorem mirror_machine (p : Machine) :
    machine.symm (reverse p) = reverse (machine p) := by
  rcases p with ⟨x,w,m⟩
  change ((step x).swap,(step w).swap,xor m ((!closed (step w).swap) && port x)) =
         ((step x).swap,(step w).swap,xor m ((!closed w) && port x))
  rw [closed_reverse]

theorem both_ways (x : Field) (n : ℕ) :
    let p : Machine := ((x,x),seed,false)
    ((machine^[n+1]) p).2.2 = x root ∧
      ((machine.symm^[n+1]) p).2.2 = x root := by
  let p : Machine := ((x,x),seed,false)
  have s (k : ℕ) : (machine.symm^[k]) p = reverse ((machine^[k]) p) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply',iterate_succ_apply',ih,mirror_machine]
  have f : ((machine^[n+1]) p).2.2 = x root := by
    unfold p machine
    rw [autonomous,two_end_write seed (Set.mem_singleton _) x n]
  refine ⟨f,?_⟩
  change ((machine.symm^[n+1]) p).2.2 = x root
  rw [s]
  exact f

-- The controller of a successful independent write contains a clock,
-- even if its sensor exposes just one bit of that clock.
theorem controller_age (F : Equiv.Perm X) (S : Set X) (obs : X → C)
    (G : C → Bool → Equiv.Perm Bool) (w : writes F S obs G)
    {x y : X} (a : x ∈ S) (b : y ∈ S) {n k : ℕ}
    (eq : (F^[n]) x = (F^[k]) y) : n = k ∧ x = y := by
  let D := fun z => obs z ∈ obs '' S
  have h := must_separate F S obs G w
  have sw (z : X) (hz : z ∈ S) : switches F D z := by
    have off (i : ℕ) : ¬ D ((F^[i+1]) z) := by
      rintro ⟨a,ha,e⟩
      exact h a ha z hz i e
    have initial : D z := Set.mem_image_of_mem _ hz
    have first : ¬ D (F z) := off 0
    exact ⟨fun e => first (e ▸ initial),fun i => propext (iff_of_false (off i) first)⟩
  exact hidden_age F D (sw _ a) (sw _ b) eq

open MeasureTheory

-- Preimages of a one-time event never overlap. In a stationary
-- probability law the event must have probability zero.
theorem null_start [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (F : Equiv.Perm X) (pres : MeasurePreserving F μ μ) {S : Set X}
    (meas : MeasurableSet S) (once : ∀ x ∈ S, ∀ n : ℕ, (F^[n+1]) x ∉ S) :
    μ.real S = 0 := by
  let T := ⋃ n : ℕ, F^[n] ⁻¹' S
  have mt : MeasurableSet T := MeasurableSet.iUnion fun n => (pres.iterate n).measurable meas
  have d : Disjoint S (F ⁻¹' T) := by
    rw [Set.disjoint_left]
    intro x hx e
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp (show F x ∈ T from e)
    apply once x hx n
    rw [iterate_succ_apply]
    exact hn
  have sub : S ∪ F ⁻¹' T ⊆ T := by
    rintro x (hx|hx)
    · exact Set.mem_iUnion.mpr ⟨0,hx⟩
    · obtain ⟨n,hn⟩ := Set.mem_iUnion.mp (show F x ∈ T from hx)
      exact Set.mem_iUnion.mpr ⟨n+1,show (F^[n+1]) x ∈ S by rw [iterate_succ_apply]; exact hn⟩
  have le := measureReal_mono sub (measure_ne_top μ T)
  have e : μ.real (F ⁻¹' T) = μ.real T := by
    rw [measureReal_def,measureReal_def,pres.measure_preimage mt.nullMeasurableSet]
  rw [measureReal_union d (pres.measurable mt),e] at le
  exact le_antisymm (by linarith) measureReal_nonneg

theorem switch_null [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (F : Equiv.Perm X) (D : X → Y) (pres : MeasurePreserving F μ μ)
    {S : Set X} (meas : MeasurableSet S) (h : ∀ x ∈ S, switches F D x) :
    μ.real S = 0 :=
  null_start F pres meas fun x hx n e => past_switch F D (h x hx) n (h _ e)

theorem trigger_null [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (F : Equiv.Perm X) (S : Set X) (obs : X → C)
    (G : C → Bool → Equiv.Perm Bool) (w : writes F S obs G)
    (pres : MeasurePreserving F μ μ) (meas : MeasurableSet S) : μ.real S = 0 :=
  null_start F pres meas fun x hx n e => must_separate F S obs G w _ e x hx n rfl

end DeepThought.KnotRegister
