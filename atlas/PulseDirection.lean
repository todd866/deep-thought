import PulseEcho

/-! A clock's complete light history can lose the direction of a reversible
program. One additional local phase bit suffices at the two switches. -/
namespace DeepThought.PulseDirection
open ExchangePulse PulseWake PulseEcho
open scoped Classical
noncomputable section

variable {V E W : Type} {inc : V → E → Prop} {d : E → ℕ} {D : ℕ}
variable (i j : E)

def history (x : Pair inc) (n : ℕ) := flag inc i j ((dynamics inc)^[n] x)

-- The only phase information visible in the entire forward trace is agreement.
theorem same_history (h : Corridor inc d D) (hd : 2 ≤ D) (hi : d i = 0) (hj : d j = 1)
    (b c : E → Bool) (agree : (b i = b j) ↔ (c i = c j)) :
    history i j (scene inc d b 0) = history i j (scene inc d c 0) := by
  funext n
  unfold history
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases in_cycle : n < 4*travel D
    · by_cases first : n ≤ 2*travel D
      · rw [window b h hd i j hi hj n first,window c h hd i j hi hj n first]
        have a : (b i == b j) = (c i == c j) := by
          have eq : ∀ x y u v : Bool, (x = y ↔ u = v) → (x == y) = (u == v) := by decide
          exact eq _ _ _ _ agree
        rw [a]
      · have rem : n - 2*travel D ≤ 2*travel D := by omega
        rw [show n = (n-2*travel D)+2*travel D by omega,
          far_window b h hd i j hi hj _ rem,far_window c h hd i j hi hj _ rem]
        have a : (b i != b j) = (c i != c j) := by
          have eq : ∀ x y u v : Bool, (x = y ↔ u = v) → (x != y) = (u != v) := by decide
          exact eq _ _ _ _ agree
        rw [a]
    · have lt : n-4*travel D < n := by unfold travel at *; omega
      rw [show n = (n-4*travel D)+4*travel D by omega,
        Function.iterate_add_apply,Function.iterate_add_apply,returns b h,returns c h]
      exact ih _ lt

theorem reversed_history (h : Corridor inc d D) (hd : 2 ≤ D) (hi : d i = 0) (hj : d j = 1)
    (b : E → Bool) :
    history i j (flipPair inc (scene inc d b 0)) =
      fun n => history i j (scene inc d b 0) (n + 2*travel D) := by
  rw [flip_origin]
  have diff : D - 1 ≠ 0 := by omega
  have eq : (reverseBits d b i = reverseBits d b j) ↔ (both D d b i = both D d b j) := by
    cases ei : b i <;> cases ej : b j <;>
      simp [both,reverseBits,opposite,toggle,colour,hi,hj,diff,show D ≠ 0 by omega,ei,ej]
  rw [same_history i j h hd hi hj _ _ eq]
  funext n
  unfold history
  rw [Function.iterate_add_apply,round_trip b h]

theorem plays_backwards (x : Pair inc) (n : ℕ) :
    history i j (flipPair inc x) n = flag inc i j ((dynamics inc).symm^[n] x) := by
  have e : (dynamics inc)^[n] (flipPair inc x) = flipPair inc ((dynamics inc).symm^[n] x) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
      rfl
  unfold history
  rw [e,flip_flag]

theorem light_obstruction (h : Corridor inc d D) (hd : 2 ≤ D) (hi : d i = 0) (hj : d j = 1)
    (b : E → Bool) (J : (ℕ → Bool) → ℤ)
    (phase : ∀ k, J (fun n => history i j (scene inc d b 0) (n+k)) =
      J (history i j (scene inc d b 0)))
    (odd : J (fun n => flag inc i j ((dynamics inc).symm^[n] (scene inc d b 0))) =
      -J (history i j (scene inc d b 0))) :
    J (history i j (scene inc d b 0)) = 0 := by
  have eq := reversed_history i j h hd hi hj b
  have back := funext (plays_backwards i j (scene inc d b 0))
  rw [← back,eq,phase] at odd
  omega

-- A local signed sample is zero while the light is off. During a lit
-- interval the second site's current bit supplies the sign.
def bitSign (x : Trit) : ℤ := if x = some true then 1 else -1

def sample (p : Pair inc) : ℤ :=
  if flag inc i j p then bitSign (p.val.2 j) else 0

def kick (p q : Pair inc) : ℤ := sample i j p + sample i j q

theorem reverse_sample (p : Pair inc) :
    sample i j (flipPair inc p) = -sample i j p := by
  have e : ∀ x y z w : Trit, readPair x y z w = true → bitSign z = -bitSign w := by
    unfold bitSign
    decide
  unfold sample
  rw [flip_flag]
  split
  · rename_i lit
    exact e _ _ _ _ lit
  · simp

theorem reverse_kick (p q : Pair inc) :
    kick i j (flipPair inc q) (flipPair inc p) = -kick i j p q := by
  unfold kick
  rw [reverse_sample,reverse_sample]
  omega

theorem cancellation (p : Pair inc) (lit : flag inc i j p = flag inc i j (dynamics inc p)) :
    kick i j p (dynamics inc p) = 0 := by
  have k := reverse_sample i j (dynamics inc p)
  rw [← neg_eq_iff_eq_neg] at k
  unfold kick
  rw [← k]
  unfold sample
  rw [flip_flag,← lit]
  change (if flag inc i j p then bitSign (p.val.2 j) else 0) +
    -(if flag inc i j p then bitSign (p.val.2 j) else 0) = 0
  exact add_neg_cancel _

theorem unit_kick (p : Pair inc) :
    kick i j p (dynamics inc p) = 0 ∨ kick i j p (dynamics inc p) = 1 ∨
    kick i j p (dynamics inc p) = -1 := by
  by_cases e : flag inc i j p = flag inc i j (dynamics inc p)
  · exact .inl (cancellation i j p e)
  · unfold kick sample bitSign
    split_ifs <;> simp_all

-- The memory coordinate itself is even under time reversal.
variable (P : Equiv.Perm W)

def reflect (z : Pair inc × W) := (flipPair inc z.1,z.2)

def joint (inc : V → E → Prop) : Equiv.Perm (Pair inc × W) where
  toFun z := (dynamics inc z.1,(P ^ kick i j z.1 (dynamics inc z.1)) z.2)
  invFun z := ((dynamics inc).symm z.1,(P ^ (-kick i j ((dynamics inc).symm z.1) z.1)) z.2)
  left_inv z := by simp [zpow_neg]
  right_inv z := by simp [zpow_neg]

theorem update (p : Pair inc) (w : W) :
    joint i j P inc (p,w) = (dynamics inc p,(P ^ kick i j p (dynamics inc p)) w) := rfl

theorem undo (z : Pair inc × W) : joint i j P inc (reflect (joint i j P inc z)) = reflect z := by
  rcases z with ⟨p,w⟩
  have e : dynamics inc (flipPair inc (dynamics inc p)) = flipPair inc p := reverse_step inc p
  rw [update]
  unfold reflect
  dsimp only
  rw [update,e,reverse_kick,zpow_neg]
  simp

theorem rewind (z : Pair inc × W) (n : ℕ) :
    (joint i j P inc)^[n] (reflect ((joint i j P inc)^[n] z)) = reflect z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply',undo,ih]

-- The program direction is positive when the starting bit at level one is false.
def direction (a : Bool) : ℤ := if a then -1 else 1
variable (b : E → Bool)

theorem first_sample (h : Corridor inc d D) (hd : 2 ≤ D) (hi : d i = 0) (hj : d j = 1)
    (same : b i = b j) :
    sample i j ((dynamics inc)^[6] (scene inc d b 0)) = direction (b j) := by
  have ok : 6 ≤ travel D := by unfold travel; omega
  unfold sample
  rw [outgoing b h i j hi hj 6 ok,crossing b h _ ok]
  have u : (scene inc d b 6).val.2 j = some (!(b j)) := by
    have e := (settled d b j 6 (by omega)).2
    change layer d b (6+1) j = _
    rw [e,hj]
    rfl
  rw [u,same]
  cases b j <;> rfl

theorem last_sample (h : Corridor inc d D) (hd : 2 ≤ D) (hi : d i = 0) (hj : d j = 1)
    (same : b i = b j) :
    sample i j ((dynamics inc)^[4*D] (scene inc d b 0)) = direction (b j) := by
  let c := reverseBits d (both D d b)
  have diff : D - 1 ≠ 0 := by omega
  have ci : c i = !(b i) := by
    simp [c,reverseBits,both,toggle,colour,opposite,hi,show D ≠ 0 by omega]
  have cj : c j = !(b j) := by simp [c,reverseBits,both,toggle,colour,opposite,hj,diff]
  have e := mirror ((dynamics inc)^[4*D] (scene inc d b 0)) 6
  rw [← Function.iterate_add_apply,show 6+4*D = 2*travel D by unfold travel; omega,
    round_trip b h,flip_origin] at e
  have v := congrArg (sample i j) e
  rw [reverse_sample,first_sample i j c h hd hi hj (by rw [ci,cj,same]),cj] at v
  have a : direction (!(b j)) = -direction (b j) := by cases b j <;> rfl
  omega

theorem commands (h : Corridor inc d D) (hd : 2 ≤ D) (hi : d i = 0) (hj : d j = 1)
    (n : ℕ) (hn : n < 2*travel D) :
    kick i j ((dynamics inc)^[n] (scene inc d b 0)) ((dynamics inc)^[n+1] (scene inc d b 0)) =
      if b i = b j ∧ (n = 5 ∨ n = 4*D) then direction (b j) else 0 := by
  split
  · rename_i active
    obtain ⟨same,rfl|rfl⟩ := active
    · unfold kick
      rw [first_sample i j b h hd hi hj same]
      have off : flag inc i j ((dynamics inc)^[5] (scene inc d b 0)) = false := by
        rw [window b h hd i j hi hj _ hn.le]
        rfl
      unfold sample
      rw [off]
      simp
    · unfold kick
      rw [last_sample i j b h hd hi hj same]
      have off : flag inc i j ((dynamics inc)^[4*D+1] (scene inc d b 0)) = false := by
        rw [window b h hd i j hi hj _ hn]
        simp
      unfold sample
      rw [off]
      simp
  · rename_i quiet
    rw [Function.iterate_succ_apply']
    apply cancellation
    rw [← Function.iterate_succ_apply' (dynamics inc),window b h hd i j hi hj n hn.le,
      window b h hd i j hi hj (n+1) hn]
    by_cases same : b i = b j
    · have bad : ¬(n = 5 ∨ n = 4*D) := fun u => quiet ⟨same,u⟩
      have iff : (6 ≤ n ∧ n ≤ 4*D) ↔ (6 ≤ n+1 ∧ n+1 ≤ 4*D) := by omega
      simp only [iff]
    · have u : ∀ a c : Bool, a ≠ c → (a == c) = false := by decide
      rw [u _ _ same]
      simp

def balance (D : ℕ) (a c : Bool) (n : ℕ) : ℤ :=
  if a = c then
    if n ≤ 5 then 0 else if n ≤ 4*D then direction c else 2*direction c
  else 0

theorem balance_step (D : ℕ) (hd : 2 ≤ D) (a c : Bool) (n : ℕ) :
    balance D a c (n+1) =
    (if a = c ∧ (n = 5 ∨ n = 4*D) then direction c else 0) + balance D a c n := by
  by_cases same : a = c
  · simp only [balance,same,ite_true,true_and]
    split_ifs <;> omega
  · simp [balance,same]

theorem follow (h : Corridor inc d D) (hd : 2 ≤ D) (hi : d i = 0) (hj : d j = 1)
    (w : W) (n : ℕ) (hn : n ≤ 2*travel D) :
    (joint i j P inc)^[n] (scene inc d b 0,w) =
    ((dynamics inc)^[n] (scene inc d b 0),(P ^ balance D (b i) (b j) n) w) := by
  induction n with
  | zero => simp [balance]
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih (by omega),update,← Function.iterate_succ_apply' (dynamics inc),
      commands i j b h hd hi hj n hn,balance_step D hd,zpow_add,Equiv.Perm.mul_apply]

theorem half_program (h : Corridor inc d D) (hd : 2 ≤ D) (hi : d i = 0) (hj : d j = 1)
    (w : W) :
    (joint i j P inc)^[2*travel D] (scene inc d b 0,w) =
    (scene inc d (both D d b) 0,(P ^ (if b i = b j then 2*direction (b j) else 0)) w) := by
  rw [follow i j P b h hd hi hj w _ le_rfl,round_trip b h]
  simp [balance,show ¬ 2*travel D ≤ 5 by unfold travel; omega,
    show ¬ 2*travel D ≤ 4*D by unfold travel; omega]

theorem cycle_program (h : Corridor inc d D) (hd : 2 ≤ D) (hi : d i = 0) (hj : d j = 1)
    (w : W) :
    (joint i j P inc)^[4*travel D] (scene inc d b 0,w) =
    (scene inc d b 0,(P ^ (2*direction (b j))) w) := by
  rw [show 4*travel D = 2*travel D+2*travel D by omega,Function.iterate_add_apply,
    half_program i j P b h hd hi hj,half_program i j P _ h hd hi hj,reset]
  have diff : D - 1 ≠ 0 := by omega
  have neg : both D d b i = !(b i) := by simp [both,toggle,opposite,colour,hi,show D ≠ 0 by omega]
  have keep : both D d b j = b j := by simp [both,toggle,opposite,colour,hj,diff]
  rw [neg,keep]
  cases b i <;> cases b j <;> simp

theorem cycles (h : Corridor inc d D) (hd : 2 ≤ D) (hi : d i = 0) (hj : d j = 1)
    (w : W) (k : ℕ) :
    (joint i j P inc)^[4*travel D*k] (scene inc d b 0,w) =
    (scene inc d b 0,(P ^ (2*direction (b j)*(k : ℤ))) w) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,add_comm _ (4*travel D),Function.iterate_add_apply,ih,
      cycle_program i j P b h hd hi hj,Nat.cast_succ,mul_add,mul_one,add_comm,
      zpow_add,Equiv.Perm.mul_apply]

open ExchangeRotor in
theorem signed_archive (x : Tape) (n : ℤ) :
    (writer ^ n) (0,x) = (n,segment x n) := by
  induction n using Int.induction_on with
  | zero =>
    simpa using archive x 0
  | succ k ih =>
    rw [add_comm,zpow_add,zpow_one,Equiv.Perm.mul_apply,ih,archive_step,add_comm]
  | pred k ih =>
    rw [sub_eq_add_neg,add_comm,zpow_add,zpow_neg,zpow_one,Equiv.Perm.mul_apply,ih]
    apply writer.injective
    rw [show ∀ p : ℤ × Tape, writer (writer⁻¹ p) = p from writer.apply_symm_apply,archive_step]
    simp

open ExchangeRotor in
theorem tape (h : Corridor inc d D) (hd : 2 ≤ D) (hi : d i = 0) (hj : d j = 1)
    (x : Tape) (k : ℕ) :
    (joint i j writer inc)^[4*travel D*k] (scene inc d b 0,(0,x)) =
    (scene inc d b 0,(2*direction (b j)*(k : ℤ),segment x (2*direction (b j)*(k : ℤ)))) := by
  rw [cycles i j writer b h hd hi hj,signed_archive]

-- Change just the two observed preparation bits. This operation is its own inverse.
def complement : Equiv.Perm (E → Bool) where
  toFun c r := if r = i ∨ r = j then !(c r) else c r
  invFun c r := if r = i ∨ r = j then !(c r) else c r
  left_inv c := by funext r; dsimp only; split_ifs <;> simp
  right_inv c := by funext r; dsimp only; split_ifs <;> simp

theorem paired (h : Corridor inc d D) (hd : 2 ≤ D) (hi : d i = 0) (hj : d j = 1) :
    history i j (scene inc d (complement i j b) 0) = history i j (scene inc d b 0) ∧
      direction (complement i j b j) = -direction (b j) := by
  constructor
  · apply same_history i j h hd hi hj
    simp [complement]
  · cases e : b j <;> simp [complement,e,direction]

theorem hidden_direction (h : Corridor inc d D) (hd : 2 ≤ D) (hi : d i = 0) (hj : d j = 1)
    (read : (ℕ → Bool) → ℤ) :
    ¬ ∀ c, read (history i j (scene inc d c 0)) = 2*direction (c j) := by
  intro all
  let x : E → Bool := fun _ => false
  have y := all (complement i j x)
  obtain ⟨e,u⟩ := paired i j x h hd hi hj
  rw [e,u,all] at y
  norm_num [x,direction] at y

-- Even selecting histories by an arbitrary function of the whole light trace
-- cannot bias the mean signed displacement under a symmetric preparation law.
theorem no_bias [Fintype E] (h : Corridor inc d D) (hd : 2 ≤ D) (hi : d i = 0) (hj : d j = 1)
    (weight : (E → Bool) → ℝ) (symmetric : ∀ c, weight (complement i j c) = weight c)
    (score : (ℕ → Bool) → ℝ) :
    ∑ c : E → Bool, weight c * score (history i j (scene inc d c 0)) *
      (2 * (direction (c j) : ℝ)) = 0 := by
  let f (c : E → Bool) := weight c * score (history i j (scene inc d c 0)) *
    (2 * (direction (c j) : ℝ))
  have anti (c : E → Bool) : f (complement i j c) = -f c := by
    obtain ⟨e,u⟩ := paired i j c h hd hi hj
    unfold f
    rw [e,u,symmetric]
    simp
  have eq := Equiv.sum_comp (complement i j) f
  simp only [anti,Finset.sum_neg_distrib] at eq
  change ∑ c, f c = 0
  linarith

-- Give the observer all blank positions and all cross-time comparisons,
-- including between different sites. Only the absolute bit labels are withheld.
def invert (a : Trit) : Trit := a.map Bool.not

theorem invert_eq (a c : Trit) : invert a = invert c ↔ a = c := by
  have eq : ∀ v w : Trit, invert v = invert w ↔ v = w := by decide
  exact eq a c

theorem invert_blank (a : Trit) : invert a = none ↔ a = none :=
  invert_eq a none

theorem invert_digit (off : Prop) (x y : Trit) :
    digit off (invert x) (invert y) = invert (digit off x y) := by
  by_cases h : off
  · simp [digit,h,invert]
  · simp only [digit,ite_eq_right h,Equiv.swap_apply_def,invert_blank,invert_eq]
    split_ifs <;> rfl

def relabel (p : Pair inc) : Pair inc :=
  ⟨(fun r => invert (p.val.1 r),fun r => invert (p.val.2 r)),by
    simpa only [legal,hole,invert_blank] using p.property⟩

theorem relabel_step (p : Pair inc) :
    dynamics inc (relabel p) = relabel (dynamics inc p) := by
  apply Subtype.ext
  refine Prod.ext rfl ?_
  funext r
  change digit (block inc (fun k => invert (p.val.2 k)) r)
    (invert (p.val.2 r)) (invert (p.val.1 r)) =
    invert (digit (block inc p.val.2 r) (p.val.2 r) (p.val.1 r))
  simp only [block,hole,invert_blank,invert_digit]

theorem relabel_back (p : Pair inc) :
    (dynamics inc).symm (relabel p) = relabel ((dynamics inc).symm p) := by
  apply (dynamics inc).injective
  rw [relabel_step,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

structure Place (E : Type) where
  past : Bool
  age : ℕ
  site : E

def stream (p : Pair inc) (r : Place E) : Trit :=
  if r.past then ((dynamics inc).symm^[r.age] p).val.2 r.site
  else ((dynamics inc)^[r.age] p).val.2 r.site

def matchesAll (p q : Pair inc) : Prop :=
  (∀ r, stream p r = none ↔ stream q r = none) ∧
  ∀ r s, stream p r = stream p s ↔ stream q r = stream q s

theorem stream_invert (p : Pair inc) (r : Place E) :
    stream (relabel p) r = invert (stream p r) := by
  have e (f : Pair inc → Pair inc) (k : ∀ z, f (relabel z) = relabel (f z)) (n : ℕ) :
      f^[n] (relabel p) = relabel (f^[n] p) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,k]
  unfold stream
  split
  · rw [e _ relabel_back]; rfl
  · rw [e _ relabel_step]; rfl

theorem same_comparisons (p : Pair inc) : matchesAll p (relabel p) := by
  constructor
  · intro r
    rw [stream_invert,invert_blank]
  · intro r s
    rw [stream_invert,stream_invert,invert_eq]

theorem relabel_launch (inc : V → E → Prop) (d : E → ℕ) :
    relabel (scene inc d b 0) = scene inc d (fun k => !(b k)) 0 := by
  apply Subtype.ext
  apply Prod.ext
  · funext r
    change invert (layer d b 0 r) = layer d (fun k => !(b k)) 0 r
    rw [(initial d b r).1,(initial d _ r).1]
    unfold colour
    split <;> rfl
  · funext r
    change invert (layer d b 1 r) = layer d (fun k => !(b k)) 1 r
    rw [(initial d b r).2,(initial d _ r).2]
    rfl

theorem exact_ambiguity (inc : V → E → Prop) (d : E → ℕ) (c : E → Bool) (anchor : E) :
    matchesAll (scene inc d b 0) (scene inc d c 0) ↔ c = b ∨ c = (fun k => !(b k)) := by
  constructor
  · intro data
    have comparison (k : E) : b anchor = b k ↔ c anchor = c k := by
      have z := data.2 ⟨false,0,anchor⟩ ⟨false,0,k⟩
      change layer d b 1 anchor = layer d b 1 k ↔ layer d c 1 anchor = layer d c 1 k at z
      rw [(initial d b anchor).2,(initial d b k).2,(initial d c anchor).2,
        (initial d c k).2,Option.some.injEq,Option.some.injEq] at z
      exact z
    have two : ∀ x y u v : Bool, (x = y ↔ u = v) →
        (u = x → v = y) ∧ (u ≠ x → v = !y) := by decide
    by_cases e : c anchor = b anchor
    · exact .inl (funext fun k => (two _ _ _ _ (comparison k)).1 e)
    · exact .inr (funext fun k => (two _ _ _ _ (comparison k)).2 e)
  · rintro (rfl|rfl)
    · exact ⟨fun _ => Iff.rfl,fun _ _ => Iff.rfl⟩
    · rw [← relabel_launch]
      exact same_comparisons _

theorem one_anchor (inc : V → E → Prop) (d : E → ℕ) (c : E → Bool) (anchor : E) :
    (matchesAll (scene inc d b 0) (scene inc d c 0) ∧ c anchor = b anchor) ↔ c = b := by
  rw [exact_ambiguity b inc d c anchor]
  constructor
  · rintro ⟨eq|eq,same⟩
    · exact eq
    · rw [eq] at same
      simp at same
  · rintro rfl
    exact ⟨.inl rfl,rfl⟩

open ExchangeRotor in
def displacement (inc : V → E → Prop) (d : E → ℕ) (D : ℕ) (x : Tape) : ℤ :=
  ((joint i j writer inc)^[4*travel D] (scene inc d b 0,(0,x))).2.1

open ExchangeRotor in
theorem paired_tapes (h : Corridor inc d D) (hd : 2 ≤ D) (hi : d i = 0) (hj : d j = 1)
    (x : Tape) :
    ∃ c, matchesAll (scene inc d b 0) (scene inc d c 0) ∧
      displacement i j b inc d D x = 2*direction (b j) ∧
      displacement i j c inc d D x = -(2*direction (b j)) ∧
      displacement i j c inc d D x ≠ displacement i j b inc d D x := by
  let c : E → Bool := fun k => !(b k)
  have move (a : E → Bool) : displacement i j a inc d D x = 2*direction (a j) := by
    unfold displacement
    rw [cycle_program i j writer a h hd hi hj,signed_archive]
  refine ⟨c,(exact_ambiguity b inc d c j).mpr (.inr rfl),move b,?_⟩
  rw [move c,move b]
  cases e : b j <;> norm_num [c,e,direction]

end
end DeepThought.PulseDirection
