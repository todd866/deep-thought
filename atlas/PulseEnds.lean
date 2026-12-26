import PulseDirection

/-! The minimum spatial reach of a label-independent arrow in the exchange
network. Observers may use their complete two-sided histories. -/
namespace DeepThought.PulseEnds
open ExchangePulse PulseWake PulseEcho
open PulseDirection (invert invert_blank invert_digit relabel relabel_step)
open scoped Classical
noncomputable section

variable {V E W : Type} {inc : V → E → Prop} {d : E → ℕ} {D : ℕ}

-- A choice of labels at one site has no effect on the other sites.
def paint (c : Bool) (x : Trit) := if c then invert x else x

theorem paint_blank (c : Bool) (x : Trit) : paint c x = none ↔ x = none := by
  cases c <;> simp [paint,invert_blank]

theorem paint_digit (c : Bool) (off : Prop) (x y : Trit) :
    digit off (paint c x) (paint c y) = paint c (digit off x y) := by
  cases c <;> simp [paint,invert_digit]

def mask (a : E → Bool) (p : Pair inc) : Pair inc :=
  ⟨(fun r => paint (a r) (p.val.1 r),fun r => paint (a r) (p.val.2 r)),by
    simpa only [legal,hole,paint_blank] using p.property⟩

theorem mask_step (a : E → Bool) (p : Pair inc) :
    dynamics inc (mask a p) = mask a (dynamics inc p) := by
  apply Subtype.ext
  refine Prod.ext rfl ?_
  funext r
  change digit (block inc (fun k => paint (a k) (p.val.2 k)) r)
    (paint (a r) (p.val.2 r)) (paint (a r) (p.val.1 r)) =
    paint (a r) (digit (block inc p.val.2 r) (p.val.2 r) (p.val.1 r))
  simp only [block,hole,paint_blank,paint_digit]

theorem mask_past (a : E → Bool) (p : Pair inc) :
    (dynamics inc).symm (mask a p) = mask a ((dynamics inc).symm p) := by
  apply (dynamics inc).injective
  rw [mask_step,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

theorem mask_launch (inc : V → E → Prop) (d : E → ℕ) (b c : E → Bool) :
    mask (fun i => b i != c i) (scene inc d b 0) = scene inc d c 0 := by
  apply Subtype.ext
  apply Prod.ext
  · funext r
    change paint (b r != c r) (layer d b 0 r) = layer d c 0 r
    rw [(initial d b r).1,(initial d c r).1]
    unfold colour
    split <;> cases b r <;> cases c r <;> rfl
  · funext r
    change paint (b r != c r) (layer d b 1 r) = layer d c 1 r
    rw [(initial d b r).2,(initial d c r).2]
    cases b r <;> cases c r <;> rfl

def agrees (S : Set E) (p q : Pair inc) : Prop :=
  ∀ i ∈ S, ∀ n : ℕ,
    probe i ((dynamics inc)^[n] p) = probe i ((dynamics inc)^[n] q) ∧
    probe i ((dynamics inc).symm^[n] p) = probe i ((dynamics inc).symm^[n] q)

theorem hidden_changes (inc : V → E → Prop) (d : E → ℕ) (b c : E → Bool) (S : Set E)
    (same : ∀ i ∈ S, b i = c i) : agrees S (scene inc d b 0) (scene inc d c 0) := by
  rw [← mask_launch inc d b c]
  intro i hi n
  let a := fun r => b r != c r
  have localEq (f : Pair inc → Pair inc) (comm : ∀ p, f (mask a p) = mask a (f p)) :
      probe i (f^[n] (scene inc d b 0)) = probe i (f^[n] (mask a (scene inc d b 0))) := by
    have e : f^[n] (mask a (scene inc d b 0)) = mask a (f^[n] (scene inc d b 0)) := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,comm]
    rw [e]
    simp [probe,mask,paint,a,same i hi]
  exact ⟨localEq _ (mask_step a),localEq _ (mask_past a)⟩

-- The current J is a scalar per cycle, with no privileged clock origin.
-- The two symmetry conditions on periodic states suffice.
structure Reader (S : Set E) (period : ℕ) (J : Pair inc → ℤ) : Prop where
  visible : ∀ p q, agrees S p q → J p = J q
  neutral : ∀ p, J (relabel p) = J p
  shift : ∀ p, (dynamics inc)^[period] p = p → ∀ k, J ((dynamics inc)^[k] p) = J p
  odd : ∀ p, (dynamics inc)^[period] p = p → J (flipPair inc p) = -J p

variable {S : Set E} (b : E → Bool)

theorem miss_near (h : Corridor inc d D) (miss : ∀ r ∈ S, d r ≠ 0)
    {J : Pair inc → ℤ} (read : Reader S (4*travel D) J) :
    J (scene inc d b 0) = 0 := by
  have e : agrees S (flipPair inc (scene inc d b 0)) (relabel (scene inc d b 0)) := by
    rw [flip_origin,PulseDirection.relabel_launch]
    apply hidden_changes
    intro r hr
    simp [reverseBits,colour,miss r hr]
  have z := read.visible _ _ e
  rw [read.odd _ (returns b h),read.neutral] at z
  omega

theorem miss_far (h : Corridor inc d D) (miss : ∀ r ∈ S, d r ≠ D)
    {J : Pair inc → ℤ} (read : Reader S (4*travel D) J) :
    J (scene inc d b 0) = 0 := by
  have e : agrees S (flipPair inc (scene inc d b 0))
      (relabel ((dynamics inc)^[2*travel D] (scene inc d b 0))) := by
    rw [round_trip b h,flip_origin,PulseDirection.relabel_launch]
    apply hidden_changes
    intro r hr
    have ne : opposite D d r ≠ 0 := by
      have := h.bounded r
      have := miss r hr
      unfold opposite
      omega
    simp [reverseBits,both,toggle,colour,ne]
  have z := read.visible _ _ e
  rw [read.odd _ (returns b h),read.neutral,read.shift _ (returns b h)] at z
  omega

-- The witness uses a fixed order of the two endpoints, but no bit name.
def compareEnds (u v : Trit × Trit) : ℤ :=
  if u.1 = u.2 ∧ u.2 ≠ none ∧ live v.1 v.2 = true then
    if u.2 = v.2 then 1 else -1
  else 0

variable (i j : E)
def sample (p : Pair inc) := compareEnds (probe i p) (probe j p)
def kick (p q : Pair inc) := sample i j p + sample i j q

theorem neutral_sample (p : Pair inc) : sample i j (relabel p) = sample i j p := by
  have e : ∀ a c u v : Trit, compareEnds (invert a,invert c) (invert u,invert v) =
      compareEnds (a,c) (u,v) := by decide
  exact e _ _ _ _

theorem odd_sample (p : Pair inc) : sample i j (flipPair inc p) = -sample i j p := by
  have e : ∀ a c u v : Trit, compareEnds (c,a) (v,u) = -compareEnds (a,c) (u,v) := by decide
  exact e _ _ _ _

theorem odd_kick (p q : Pair inc) :
    kick i j (flipPair inc q) (flipPair inc p) = -kick i j p q := by
  unfold kick
  rw [odd_sample,odd_sample]
  omega

theorem unit_kick (p : Pair inc) : |kick i j p (dynamics inc p)| ≤ 1 := by
  have small (x : Pair inc) : |sample i j x| ≤ 1 := by
    unfold sample compareEnds
    split_ifs <;> decide
  by_cases z : sample i j p = 0
  · simpa only [kick,z,zero_add] using small (dynamics inc p)
  have equal : p.val.1 i = p.val.2 i ∧ p.val.2 i ≠ none := by
    unfold sample compareEnds probe at z
    split at z
    · rename_i act
      exact ⟨act.1,act.2.1⟩
    · contradiction
  have change : p.val.2 i ≠ turn inc p.val.2 p.val.1 i := by
    unfold turn
    rw [equal.1]
    obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp equal.2
    rw [ha]
    by_cases off : block inc p.val.2 i <;> simp [digit,off]
  have next : sample i j (dynamics inc p) = 0 := by
    change compareEnds (p.val.2 i,turn inc p.val.2 p.val.1 i) _ = 0
    simp [compareEnds,change]
  simpa only [kick,next,add_zero] using small p

-- Net displacement of a counter after n source updates.
def total (p : Pair inc) : ℕ → ℤ
  | 0 => 0
  | n+1 => total p n + kick i j ((dynamics inc)^[n] p) ((dynamics inc)^[n+1] p)

theorem append (p : Pair inc) (m n : ℕ) :
    total i j p (m+n) = total i j p m + total i j ((dynamics inc)^[m] p) n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [← Nat.add_assoc,total,ih,total,add_assoc,add_comm m n,Function.iterate_add_apply,
      show n+m+1 = n+1+m by omega,Function.iterate_add_apply]

theorem reverse_total (p : Pair inc) (n : ℕ) :
    total i j (flipPair inc ((dynamics inc)^[n] p)) n = -total i j p n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have e : dynamics inc (flipPair inc ((dynamics inc)^[n+1] p)) =
        flipPair inc ((dynamics inc)^[n] p) := by
      rw [Function.iterate_succ_apply']
      exact reverse_step inc _
    conv_lhs => arg 4; rw [add_comm]
    rw [append]
    simp only [total,Function.iterate_one,Function.iterate_zero_apply,zero_add,e,odd_kick,ih]
    omega

theorem total_shift (p : Pair inc) (n : ℕ) (back : (dynamics inc)^[n] p = p) (k : ℕ) :
    total i j ((dynamics inc)^[k] p) n = total i j p n := by
  have e := append i j p k n
  rw [add_comm k n,append,back] at e
  omega

theorem total_relabel (p : Pair inc) (n : ℕ) :
    total i j (relabel p) n = total i j p n := by
  have run (m : ℕ) : (dynamics inc)^[m] (relabel p) = relabel ((dynamics inc)^[m] p) := by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,relabel_step]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total,total,ih,run,run]
    simp only [kick,neutral_sample]

theorem total_agrees (si : i ∈ S) (sj : j ∈ S) (p q : Pair inc) (a : agrees S p q) (n : ℕ) :
    total i j p n = total i j q n := by
  have eq (k : ℕ) : sample i j ((dynamics inc)^[k] p) = sample i j ((dynamics inc)^[k] q) := by
    unfold sample
    rw [(a i si k).1,(a j sj k).1]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total,total,ih]
    simp only [kick,eq]

theorem total_reader (inc : V → E → Prop) (si : i ∈ S) (sj : j ∈ S) (n : ℕ) :
    Reader S n (fun p : Pair inc => total i j p n) := by
  refine ⟨fun p q e => total_agrees i j si sj p q e n,
    fun p => total_relabel i j p n,fun p e => total_shift i j p n e,?_⟩
  intro p e
  have a := reverse_total i j p n
  rw [e] at a
  exact a

-- For any readout, toggling the entire near boundary reverses its sign.
theorem near_sign (h : Corridor inc d D) {J : Pair inc → ℤ} (read : Reader S (4*travel D) J) :
    J (scene inc d (toggle d b) 0) = -J (scene inc d b 0) := by
  have e := read.neutral (flipPair inc (scene inc d b 0))
  rw [read.odd _ (returns b h),flip_origin,PulseDirection.relabel_launch] at e
  exact e

theorem far_sign (h : Corridor inc d D) {J : Pair inc → ℤ} (read : Reader S (4*travel D) J) :
    J (scene inc d (toggle (opposite D d) b) 0) = -J (scene inc d b 0) := by
  have e := read.shift _ (returns (toggle d b) h) (2*travel D)
  have cancel : toggle d (toggle d b) = b := by
    funext r
    unfold toggle colour
    split_ifs <;> simp
  rw [round_trip _ h,near_sign b h read] at e
  unfold both at e
  rw [cancel] at e
  exact e

def polarity (a c : Bool) : ℤ := if a = c then 1 else -1

theorem two_site_law (h : Corridor inc d D) (hd : 0 < D) (hi : d i = 0) (hj : d j = D)
    {J : Pair inc → ℤ} (read : Reader {i,j} (4*travel D) J) :
    J (scene inc d b 0) =
      polarity (b i) (b j) * J (scene inc d (fun _ => false) 0) := by
  let z : E → Bool := fun _ => false
  have loc (c : E → Bool) (u : b i = c i) (v : b j = c j) :
      J (scene inc d b 0) = J (scene inc d c 0) := by
    apply read.visible
    apply hidden_changes
    intro r hr
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hr
    rcases hr with rfl|rfl
    · exact u
    · exact v
  cases x : b i <;> cases y : b j
  · rw [loc z x y]; simp [polarity,z]
  · rw [loc (toggle (opposite D d) z) (by simp [toggle,colour,z,opposite,hi,x,hd.ne'])
        (by simp [toggle,colour,z,opposite,hj,y]),far_sign z h read]
    simp [polarity,z]
  · rw [loc (toggle d z) (by simp [toggle,colour,z,hi,x])
        (by simp [toggle,colour,z,hj,y,hd.ne']),near_sign z h read]
    simp [polarity,z]
  · rw [loc (fun _ => true) x y]
    have a := read.neutral (scene inc d z 0)
    rw [PulseDirection.relabel_launch] at a
    simpa [polarity,z] using a

-- The two endpoint readings along the outward traversal.
theorem at_start (hd : 0 < D) (hi : d i = 0) (hj : d j = D) (inc : V → E → Prop) :
    sample i j (scene inc d b 0) = polarity (b i) (b j) := by
  change compareEnds (layer d b 0 i,layer d b 1 i) (layer d b 0 j,layer d b 1 j) = _
  rw [(initial d b i).1,(initial d b i).2,(initial d b j).1,(initial d b j).2,hi,hj]
  cases b i <;> cases b j <;> simp [colour,hd.ne',compareEnds,live,polarity]

theorem at_three (hd : 0 < D) (hi : d i = 0) (hj : d j = D) (inc : V → E → Prop) :
    sample i j (scene inc d b 3) =
      if D = 1 then 0 else polarity (b i) (b j) := by
  change compareEnds (layer d b 3 i,layer d b 4 i) (layer d b 3 j,layer d b 4 j) = _
  by_cases one : D = 1
  · simp [layer,hi,hj,one,colour,wave,tone,compareEnds,live]
  · have a : 3 ≤ 2*D := by omega
    have c : 4 ≤ 2*D := by omega
    unfold layer
    rw [hi,hj]
    cases b i <;> cases b j <;>
      simp [one,colour,hd.ne',wave,tone,a,c,compareEnds,live,polarity]

theorem silent (hi : d i = 0) (inc : V → E → Prop) (n : ℕ) (nz : n ≠ 0) (ne : n ≠ 3) :
    sample i j (scene inc d b n) = 0 := by
  change compareEnds (layer d b n i,layer d b (n+1) i) _ = _
  by_cases early : n ≤ 2
  · interval_cases n <;> simp_all [layer,wave,compareEnds]
  · obtain ⟨a,c⟩ := settled d b i n (by omega)
    rw [a,c]
    simp [compareEnds]

def gain (D : ℕ) : ℤ := if D = 1 then 1 else 3

theorem outward (h : Corridor inc d D) (hd : 0 < D) (hi : d i = 0) (hj : d j = D) :
    total i j (scene inc d b 0) (travel D) = gain D * polarity (b i) (b j) := by
  let x := scene inc d b 0
  have bound : 4 ≤ travel D := by unfold travel; omega
  have quiet (n : ℕ) (hn : n ≤ travel D) (nz : n ≠ 0) (ne : n ≠ 3) :
      sample i j ((dynamics inc)^[n] x) = 0 := by
    unfold x
    rw [crossing b h n hn]
    exact silent b i j hi inc n nz ne
  have tail (n : ℕ) (hn : 4+n ≤ travel D) : total i j x (4+n) = total i j x 4 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [← Nat.add_assoc,total,ih (by omega)]
      unfold kick
      rw [quiet _ (by omega) (by omega) (by omega),quiet _ (by omega) (by omega) (by omega)]
      simp
  have short := tail (travel D-4) (by omega)
  rw [show 4+(travel D-4) = travel D by omega] at short
  have start : sample i j ((dynamics inc)^[0] x) = polarity (b i) (b j) :=
    at_start b i j hd hi hj inc
  have third : sample i j ((dynamics inc)^[3] x) =
      if D = 1 then 0 else polarity (b i) (b j) := by
    unfold x
    rw [crossing b h 3 (by omega)]
    exact at_three b i j hd hi hj inc
  change total i j x _ = _
  rw [short]
  simp only [total,kick,start,third,quiet 1 (by omega) (by omega) (by omega),
    quiet 2 (by omega) (by omega) (by omega),quiet 4 bound (by omega) (by omega)]
  unfold gain
  split_ifs <;> ring

theorem round (h : Corridor inc d D) (hd : 0 < D) (hi : d i = 0) (hj : d j = D) :
    total i j (scene inc d b 0) (2*travel D) = 2*gain D * polarity (b i) (b j) := by
  have e := reverse_total i j ((dynamics inc)^[travel D] (scene inc d b 0)) (travel D)
  rw [← Function.iterate_add_apply,← two_mul,round_trip b h,flip_origin,outward _ i j h hd hi hj] at e
  have neg : polarity (reverseBits d (both D d b) i) (reverseBits d (both D d b) j) =
      -polarity (b i) (b j) := by
    cases a : b i <;> cases c : b j <;>
      simp [reverseBits,both,opposite,toggle,colour,polarity,hi,hj,hd.ne',a,c]
  rw [neg] at e
  rw [two_mul,append,outward b i j h hd hi hj]
  linarith

theorem full_cycle (h : Corridor inc d D) (hd : 0 < D) (hi : d i = 0) (hj : d j = D) :
    total i j (scene inc d b 0) (4*travel D) = 4*gain D * polarity (b i) (b j) := by
  have keep : polarity (both D d b i) (both D d b j) = polarity (b i) (b j) := by
    cases a : b i <;> cases c : b j <;>
      simp [both,opposite,toggle,colour,polarity,hi,hj,hd.ne',a,c]
  rw [show 4*travel D = 2*travel D + 2*travel D by omega,append,round_trip b h,
    round b i j h hd hi hj,round _ i j h hd hi hj,keep]
  ring

-- This characterises the sets of observed sites, with no bound on the
-- observation time, computation or storage available to the reader.
theorem exact_reach (h : Corridor inc d D) (hd : 0 < D) (S : Set E) :
    (∃ J : Pair inc → ℤ, Reader S (4*travel D) J ∧ J (scene inc d b 0) ≠ 0) ↔
    (∃ i ∈ S, d i = 0) ∧ (∃ j ∈ S, d j = D) := by
  constructor
  · rintro ⟨J,read,nonzero⟩
    constructor
    · by_contra miss
      push Not at miss
      exact nonzero (miss_near b h miss read)
    · by_contra miss
      push Not at miss
      exact nonzero (miss_far b h miss read)
  · rintro ⟨⟨u,su,hu⟩,⟨v,sv,hv⟩⟩
    refine ⟨_,total_reader u v inc su sv (4*travel D),?_⟩
    rw [full_cycle b u v h hd hu hv]
    unfold gain polarity
    split_ifs <;> norm_num

-- One joint update. The sign comes only from comparing the named sites.
variable (P : Equiv.Perm W)

def coupled (inc : V → E → Prop) : Equiv.Perm (Pair inc × W) where
  toFun z := (dynamics inc z.1,(P ^ kick i j z.1 (dynamics inc z.1)) z.2)
  invFun z := ((dynamics inc).symm z.1,(P ^ (-kick i j ((dynamics inc).symm z.1) z.1)) z.2)
  left_inv z := by simp [zpow_neg]
  right_inv z := by simp [zpow_neg]

theorem execute (p : Pair inc) (w : W) (n : ℕ) :
    (coupled i j P inc)^[n] (p,w) = ((dynamics inc)^[n] p,(P ^ total i j p n) w) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,total,add_comm (total i j p n),zpow_add,Equiv.Perm.mul_apply,
      Function.iterate_succ_apply' (dynamics inc)]
    rfl

theorem rewind (p : Pair inc) (w : W) (n : ℕ) :
    (coupled i j P inc)^[n] (PulseDirection.reflect ((coupled i j P inc)^[n] (p,w))) =
      (flipPair inc p,w) := by
  rw [execute]
  unfold PulseDirection.reflect
  dsimp only
  rw [execute,mirror,reverse_total,zpow_neg]
  simp

theorem many_cycles (h : Corridor inc d D) (hd : 0 < D) (hi : d i = 0) (hj : d j = D)
    (w : W) (n : ℕ) :
    (coupled i j P inc)^[4*travel D*n] (scene inc d b 0,w) =
      (scene inc d b 0,(P ^ (4*gain D * polarity (b i) (b j) * (n : ℤ))) w) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,add_comm _ (4*travel D),Function.iterate_add_apply,ih,execute,
      returns b h,full_cycle b i j h hd hi hj,Nat.cast_succ,mul_add,mul_one,add_comm,
      zpow_add,Equiv.Perm.mul_apply]

theorem tape (h : Corridor inc d D) (hd : 0 < D) (hi : d i = 0) (hj : d j = D)
    (x : ExchangeRotor.Tape) (n : ℕ) :
    (coupled i j ExchangeRotor.writer inc)^[4*travel D*n] (scene inc d b 0,(0,x)) =
      let k := 4*gain D * polarity (b i) (b j) * (n : ℤ)
      (scene inc d b 0,(k,ExchangeRotor.segment x k)) := by
  rw [many_cycles b i j ExchangeRotor.writer h hd hi hj,PulseDirection.signed_archive]

-- Walsh coefficients use an unnormalised sum over all initial assignments.
def parity (A : Finset E) (x : E → Bool) : ℤ := ∏ k ∈ A, if x k then -1 else 1

theorem parity_flip (A : Finset E) (m : E → ℕ) (x : E → Bool) :
    parity A (toggle m x) =
      (-1 : ℤ) ^ (A.filter (fun k => m k = 0)).card * parity A x := by
  have fac : ∀ k, (if toggle m x k then (-1 : ℤ) else 1) =
      (if m k = 0 then -1 else 1) * (if x k then -1 else 1) := by
    intro k
    cases e : x k <;> by_cases z : m k = 0 <;> simp [toggle,colour,e,z]
  unfold parity
  simp_rw [fac]
  rw [Finset.prod_mul_distrib,← Finset.prod_filter,Finset.prod_const]

variable [Fintype E]
def coefficient (A : Finset E) (F : (E → Bool) → ℤ) := ∑ x, parity A x * F x

theorem coefficient_rule (A : Finset E) (F : (E → Bool) → ℤ) (m : E → ℕ) (s : ℤ)
    (square : s*s = 1) (symm : ∀ x, F (toggle m x) = s*F x)
    (nz : coefficient A F ≠ 0) :
    (-1 : ℤ) ^ (A.filter (fun k => m k = 0)).card = s := by
  have inv : Function.Involutive (toggle m) := by
    intro x
    funext k
    unfold toggle colour
    split_ifs <;> simp
  let swap : Equiv.Perm (E → Bool) := ⟨toggle m,toggle m,inv,inv⟩
  let e := (-1 : ℤ) ^ (A.filter (fun k => m k = 0)).card
  have a : (e*s) * coefficient A F = coefficient A F := by
    unfold coefficient
    rw [Finset.mul_sum]
    refine Eq.trans ?_ (Equiv.sum_comp swap (fun x => parity A x * F x))
    apply Finset.sum_congr rfl
    intro x _
    change e*s*(parity A x*F x) = parity A (toggle m x)*F (toggle m x)
    rw [parity_flip,symm]
    unfold e
    ring
  have u : e*s = 1 := mul_right_cancel₀ nz (by rw [one_mul,a])
  change e = s
  calc
    e = e * (s*s) := by rw [square,mul_one]
    _ = s := by rw [← mul_assoc,u,one_mul]

theorem walsh_selection (h : Corridor inc d D) (hd : 0 < D)
    {J : Pair inc → ℤ} (read : Reader S (4*travel D) J) (A : Finset E)
    (nz : coefficient A (fun x => J (scene inc d x 0)) ≠ 0) :
    (-1 : ℤ) ^ (A.filter (fun k => d k = 0)).card = -1 ∧
    (-1 : ℤ) ^ (A.filter (fun k => d k = D)).card = -1 ∧
    (-1 : ℤ) ^ (A.filter (fun k => d k ≠ 0 ∧ d k ≠ D)).card = 1 := by
  let F := fun x => J (scene inc d x 0)
  let mid := fun r => if d r ≠ 0 ∧ d r ≠ D then 0 else 1
  have near : ∀ x, F (toggle d x) = -1 * F x := by
    intro x
    simp only [F,near_sign x h read,neg_one_mul]
  have far : ∀ x, F (toggle (opposite D d) x) = -1 * F x := by
    intro x
    simp only [F,far_sign x h read,neg_one_mul]
  have middle : ∀ x, F (toggle mid x) = 1 * F x := by
    intro x
    have e : toggle mid x = toggle d (toggle (opposite D d) (fun k => !(x k))) := by
      funext k
      have le := h.bounded k
      unfold toggle colour opposite mid
      split_ifs <;> simp <;> omega
    have v := read.neutral (scene inc d x 0)
    rw [PulseDirection.relabel_launch] at v
    rw [e,near,far,neg_one_mul,neg_one_mul,neg_neg,one_mul]
    exact v
  have endEq : A.filter (fun k => opposite D d k = 0) = A.filter (fun k => d k = D) := by
    ext k
    have := h.bounded k
    rw [Finset.mem_filter,Finset.mem_filter]
    apply and_congr Iff.rfl
    unfold opposite
    omega
  refine ⟨coefficient_rule A F d (-1) (by decide) near nz,?_,?_⟩
  · rw [← endEq]
    exact coefficient_rule A F _ (-1) (by decide) far nz
  · simpa [mid] using coefficient_rule A F mid 1 (by decide) middle nz

end
end DeepThought.PulseEnds
