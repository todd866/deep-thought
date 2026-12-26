import PulseWake

/-! A finite medium can give exactly the same initial display as a permanent
switch. A traversal reverses the active end and toggles the departing bits. -/
namespace DeepThought.PulseEcho
open ExchangePulse PulseWake
open scoped Classical
noncomputable section

variable {V E : Type} {inc : V → E → Prop} {d : E → ℕ} {D : ℕ}

def opposite (D : ℕ) (d : E → ℕ) (i : E) := D - d i
def travel (D : ℕ) := 2*D+3
def toggle (d : E → ℕ) (b : E → Bool) (i : E) := !(colour (d i) (b i))
def both (D : ℕ) (d : E → ℕ) (b : E → Bool) := toggle (opposite D d) (toggle d b)

structure Corridor (inc : V → E → Prop) (d : E → ℕ) (D : ℕ) : Prop where
  bounded : ∀ i, d i ≤ D
  outwards : Levels inc d
  inwards : Levels inc (opposite D d)

theorem twice (h : Corridor inc d D) : opposite D (opposite D d) = d := by
  funext i
  have := h.bounded i
  unfold opposite
  omega

theorem reverse_corridor (h : Corridor inc d D) : Corridor inc (opposite D d) D := by
  refine ⟨fun i => Nat.sub_le _ _,h.inwards,?_⟩
  rw [twice h]
  exact h.outwards

theorem continuation (h : Corridor inc d D) (i : E) (hi : d i < D) :
    ahead inc d i := by
  obtain ⟨j,hj,e⟩ := h.inwards.previous i (by unfold opposite; omega)
  have := h.bounded j
  unfold opposite at e
  exact ⟨j,hj,by omega⟩

theorem reaches (h : Corridor inc d D) (i : E) (hi : d i = 0) (k : ℕ) (hk : k ≤ D) :
    ∃ j, d j = k := by
  induction k with
  | zero => exact ⟨i,hi⟩
  | succ k ih =>
    obtain ⟨j,hj⟩ := ih (by omega)
    obtain ⟨u,_,e⟩ := continuation h j (by omega)
    exact ⟨u,by omega⟩

variable (b : E → Bool)

theorem crossing (h : Corridor inc d D) (n : ℕ) (hn : n ≤ travel D) :
    (dynamics inc)^[n] (scene inc d b 0) = scene inc d b n := by
  unfold travel at hn
  exact follows_until inc d b h.outwards n (fun i e => continuation h i (by omega))

theorem arrival (h : Corridor inc d D) (i : E) :
    layer d b (travel D) i = some (colour (opposite D d i) (toggle d b i)) ∧
    layer d b (travel D+1) i = some (toggle d b i) := by
  have le := h.bounded i
  by_cases eq : d i = D
  · obtain ⟨_,_,_,a,c,_⟩ := band D (colour D (b i))
    simp only [layer,travel,opposite,toggle,eq,Nat.sub_self]
    exact ⟨a,c⟩
  · have z := settled d b i (travel D) (by unfold travel; omega)
    have nz : opposite D d i ≠ 0 := by unfold opposite; omega
    have odd : (travel D)%2 ≠ 0 := by unfold travel; omega
    rw [z.1,z.2]
    simp [toggle,tone,odd,colour,nz]

theorem reflection (h : Corridor inc d D) :
    (dynamics inc)^[travel D] (scene inc d b 0) =
      scene inc (opposite D d) (toggle d b) 0 := by
  rw [crossing b h _ le_rfl]
  apply Subtype.ext
  apply Prod.ext
  · funext i
    exact (arrival b h i).1.trans (initial (opposite D d) (toggle d b) i).1.symm
  · funext i
    exact (arrival b h i).2.trans (initial (opposite D d) (toggle d b) i).2.symm

theorem round_trip (h : Corridor inc d D) :
    (dynamics inc)^[2*travel D] (scene inc d b 0) = scene inc d (both D d b) 0 := by
  rw [two_mul,Function.iterate_add_apply,reflection b h,
    reflection _ (reverse_corridor h),twice h]
  rfl

theorem reset (D : ℕ) (d : E → ℕ) : both D d (both D d b) = b := by
  funext i
  unfold both toggle colour
  split_ifs <;> simp

theorem returns (h : Corridor inc d D) :
    (dynamics inc)^[4*travel D] (scene inc d b 0) = scene inc d b 0 := by
  rw [show 4*travel D = 2*travel D + 2*travel D by omega,Function.iterate_add_apply,
    round_trip b h,round_trip _ h,reset]

-- A concrete finite path. Every slot has two endpoints.
def path (D : ℕ) (v : ℕ) (i : Fin (D+1)) := v = i.val ∨ v = i.val+1

theorem path_corridor (D : ℕ) : Corridor (path D) Fin.val D := by
  have has : ∀ i : Fin (D+1), ∃ v, path D v i := fun i => ⟨i.val,.inl rfl⟩
  refine ⟨fun i => by omega,⟨has,?_,?_⟩,⟨has,?_,?_⟩⟩
  · rintro i j ⟨v,hi,hj⟩
    unfold path at *
    omega
  · intro i hi
    refine ⟨⟨i.val-1,by omega⟩,⟨i.val,.inl rfl,.inr ?_⟩,?_⟩ <;> dsimp <;> omega
  · rintro i j ⟨v,hi,hj⟩
    unfold path at hi hj
    unfold opposite
    omega
  · intro i hi
    unfold opposite at *
    refine ⟨⟨i.val+1,by omega⟩,⟨i.val+1,.inr rfl,.inl rfl⟩,?_⟩
    dsimp
    omega

-- A complete state between launches has a blank, even if the reader cannot see it.
theorem between (h : Corridor inc d D) (i : E) (hi : d i = 0)
    (n : ℕ) (lo : 0 < n) (lt : n < travel D) :
    ∃ j, layer d b n j = none ∨ layer d b (n+1) j = none := by
  unfold travel at lt
  obtain ⟨j,e⟩ := reaches h i hi ((n-1)/2) (by omega)
  refine ⟨j,?_⟩
  unfold layer
  rw [flash_time,flash_time]
  omega

theorem interior_ne (h : Corridor inc d D) (i : E) (hi : d i = 0)
    (n : ℕ) (lo : 0 < n) (lt : n < travel D) (d' : E → ℕ) (b' : E → Bool) :
    (dynamics inc)^[n] (scene inc d b 0) ≠ scene inc d' b' 0 := by
  rw [crossing b h n lt.le]
  intro e
  obtain ⟨j,u|u⟩ := between b h i hi n lo lt
  · have z : layer d b n j = layer d' b' 0 j := congrArg (fun p : Pair inc => p.val.1 j) e
    rw [u,(initial d' b' j).1] at z
    contradiction
  · have z : layer d b (n+1) j = layer d' b' 1 j := congrArg (fun p : Pair inc => p.val.2 j) e
    rw [u,(initial d' b' j).2] at z
    contradiction

theorem new_bit (inc : V → E → Prop) (d₁ d₂ : E → ℕ) (c : E → Bool) (i : E)
    (hc : c i ≠ b i) : scene inc d₁ c 0 ≠ scene inc d₂ b 0 := by
  intro e
  have z : layer d₁ c 1 i = layer d₂ b 1 i := congrArg (fun p : Pair inc => p.val.2 i) e
  rw [(initial d₁ c i).2,(initial d₂ b i).2] at z
  exact hc (Option.some.inj z)

theorem no_early_return (h : Corridor inc d D) (hd : 0 < D) (i : E) (hi : d i = 0)
    (n : ℕ) (hn : 0 < n) (le : n ≤ 2*travel D) :
    (dynamics inc)^[n] (scene inc d b 0) ≠ scene inc d b 0 := by
  by_cases lt : n < travel D
  · exact interior_ne b h i hi n hn lt d b
  by_cases first : n = travel D
  · rw [first,reflection b h]
    exact new_bit b inc _ _ _ i (by simp [toggle,colour,hi])
  by_cases second : n = 2*travel D
  · rw [second,round_trip b h]
    exact new_bit b inc _ _ _ i (by simp [both,toggle,colour,opposite,hi,hd.ne'])
  obtain ⟨j,hj⟩ := reaches h i hi D le_rfl
  rw [show n = (n-travel D)+travel D by omega,Function.iterate_add_apply,reflection b h]
  exact interior_ne _ (reverse_corridor h) j (by simp [opposite,hj]) _ (by omega) (by omega) d b

theorem least_period (h : Corridor inc d D) (hd : 0 < D) (i : E) (hi : d i = 0)
    (n : ℕ) (hn : 0 < n) (ret : (dynamics inc)^[n] (scene inc d b 0) = scene inc d b 0) :
    4*travel D ≤ n := by
  by_contra fail
  by_cases small : n ≤ 2*travel D
  · exact no_early_return b h hd i hi n hn small ret
  have r := returns b h
  rw [show 4*travel D = (4*travel D-n)+n by omega,Function.iterate_add_apply,ret] at r
  exact no_early_return b h hd i hi (4*travel D-n) (by omega) (by omega) r

-- Reversing about the next launch turns the return leg into an outward one.
theorem mirror (p : Pair inc) (n : ℕ) :
    (dynamics inc)^[n] (flipPair inc ((dynamics inc)^[n] p)) = flipPair inc p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have undo (z : Pair inc) : dynamics inc (flipPair inc (dynamics inc z)) = flipPair inc z :=
      reverse_step inc z
    rw [Function.iterate_succ_apply (dynamics inc),
      Function.iterate_succ_apply' (dynamics inc),undo,ih]

theorem outgoing (h : Corridor inc d D) (i j : E) (hi : d i = 0) (hj : d j = 1)
    (n : ℕ) (hn : n ≤ travel D) :
    flag inc i j ((dynamics inc)^[n] (scene inc d b 0)) =
    (decide (6 ≤ n) && (b i == b j)) := by
  rw [crossing b h n hn,schedule inc d b i j hi hj]

theorem incoming (h : Corridor inc d D) (hd : 2 ≤ D) (i j : E) (hi : d i = 0) (hj : d j = 1)
    (n m : ℕ) (tot : m+n = 2*travel D) (hm : m ≤ travel D) :
    flag inc i j ((dynamics inc)^[n] (scene inc d b 0)) =
    (decide (6 ≤ m) && (b i == b j)) := by
  have e := mirror ((dynamics inc)^[n] (scene inc d b 0)) m
  rw [← Function.iterate_add_apply,tot,round_trip b h,flip_origin] at e
  have z := congrArg (flag inc i j) e
  rw [flip_flag,outgoing _ h i j hi hj m hm] at z
  have diff : D - 1 ≠ 0 := by omega
  have inv : ∀ x y : Bool, ((!x) == (!y)) = (x == y) := by decide
  simpa [reverseBits,both,toggle,opposite,colour,hi,hj,diff,show D ≠ 0 by omega,inv] using z.symm

theorem window (h : Corridor inc d D) (hd : 2 ≤ D) (i j : E) (hi : d i = 0) (hj : d j = 1)
    (n : ℕ) (hn : n ≤ 2*travel D) :
    flag inc i j ((dynamics inc)^[n] (scene inc d b 0)) =
    (decide (6 ≤ n ∧ n ≤ 4*D) && (b i == b j)) := by
  by_cases lt : n ≤ travel D
  · rw [outgoing b h i j hi hj n lt]
    unfold travel at lt
    simp [show n ≤ 4*D by omega]
  · rw [incoming b h hd i j hi hj n (2*travel D-n) (by omega) (by omega)]
    have a : 6 ≤ 2*travel D-n ↔ 6 ≤ n ∧ n ≤ 4*D := by unfold travel at *; omega
    simp only [a]

theorem far_window (h : Corridor inc d D) (hd : 2 ≤ D) (i j : E) (hi : d i = 0) (hj : d j = 1)
    (n : ℕ) (hn : n ≤ 2*travel D) :
    flag inc i j ((dynamics inc)^[n+2*travel D] (scene inc d b 0)) =
    (decide (6 ≤ n ∧ n ≤ 4*D) && (b i != b j)) := by
  rw [Function.iterate_add_apply,round_trip b h,window _ h hd i j hi hj n hn]
  have diff : D - 1 ≠ 0 := by omega
  cases e : b i <;> cases f : b j <;>
    simp [both,toggle,colour,opposite,hi,hj,diff,show D ≠ 0 by omega,e,f]

def count (D n : ℕ) := min (n-6) (4*D-5)
variable {W : Type} (P : Equiv.Perm W)

theorem execute (h : Corridor inc d D) (hd : 2 ≤ D) (i j : E) (hi : d i = 0) (hj : d j = 1)
    (w : W) (n : ℕ) (hn : n ≤ 2*travel D) :
    (motor inc P i j)^[n] (scene inc d b 0,w) =
    ((dynamics inc)^[n] (scene inc d b 0), P^[if b i = b j then count D n else 0] w) := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih (by omega),motor_step,
      window b h hd i j hi hj n (by omega),Function.iterate_succ_apply' (dynamics inc)]
    by_cases same : b i = b j
    · by_cases lit : 6 ≤ n ∧ n ≤ 4*D
      · have add : count D (n+1) = count D n + 1 := by unfold count; omega
        simp [same,lit,add,Function.iterate_succ_apply']
      · have hold : count D (n+1) = count D n := by unfold count; omega
        simp [same,lit,hold]
    · simp [same]

theorem half_run (h : Corridor inc d D) (hd : 2 ≤ D) (i j : E) (hi : d i = 0) (hj : d j = 1)
    (w : W) :
    (motor inc P i j)^[2*travel D] (scene inc d b 0,w) =
    (scene inc d (both D d b) 0, P^[if b i = b j then 4*D-5 else 0] w) := by
  rw [execute b P h hd i j hi hj w _ le_rfl,round_trip b h,
    show count D (2*travel D) = 4*D-5 by unfold count travel; omega]

theorem cycle_run (h : Corridor inc d D) (hd : 2 ≤ D) (i j : E) (hi : d i = 0) (hj : d j = 1)
    (w : W) :
    (motor inc P i j)^[4*travel D] (scene inc d b 0,w) = (scene inc d b 0,P^[4*D-5] w) := by
  rw [show 4*travel D = 2*travel D + 2*travel D by omega,Function.iterate_add_apply,
    half_run b P h hd i j hi hj,half_run _ P h hd i j hi hj,reset]
  have diff : D - 1 ≠ 0 := by omega
  have neg : both D d b i = !(b i) := by simp [both,toggle,opposite,colour,hi,show D ≠ 0 by omega]
  have keep : both D d b j = b j := by simp [both,toggle,opposite,colour,hj,diff]
  rw [neg,keep]
  cases b i <;> cases b j <;> rfl

theorem many_cycles (h : Corridor inc d D) (hd : 2 ≤ D) (i j : E) (hi : d i = 0) (hj : d j = 1)
    (w : W) (k : ℕ) :
    (motor inc P i j)^[4*travel D*k] (scene inc d b 0,w) =
    (scene inc d b 0,P^[(4*D-5)*k] w) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,Nat.mul_succ,add_comm _ (4*travel D),add_comm _ (4*D-5),
      Function.iterate_add_apply,ih,cycle_run b P h hd i j hi hj,Function.iterate_add_apply]

open ExchangeRotor in
theorem record (h : Corridor inc d D) (hd : 2 ≤ D) (i j : E) (hi : d i = 0) (hj : d j = 1)
    (x : Tape) (k : ℕ) :
    (motor inc writer i j)^[4*travel D*k] (scene inc d b 0,(0,x)) =
    (scene inc d b 0,((↑((4*D-5)*k : ℕ) : ℤ),segment x ((4*D-5)*k : ℕ))) := by
  rw [many_cycles b writer h hd i j hi hj,archive]

-- Inspect every symbol at a slot, including its older layer.
def probe (i : E) (p : Pair inc) : Trit × Trit := (p.val.1 i,p.val.2 i)

theorem odd_shift (D m : ℕ) (a : Bool) : tone a (m+travel D) = !(tone a m) := by
  unfold tone travel
  split_ifs <;> simp <;> omega

theorem first_difference (h : Corridor inc d D) (i : E) (inside : d i < D)
    (n : ℕ) (before : n + 2*d i ≤ 4*D+3) :
    probe i ((dynamics inc)^[n] (scene inc d b 0)) = probe i (scene inc d b n) ↔
      n + 2*d i < 4*D+3 := by
  by_cases short : n ≤ travel D
  · rw [crossing b h _ short]
    unfold travel at short
    exact iff_of_true rfl (by omega)
  obtain ⟨m,hm⟩ : ∃ m, n = m+travel D := ⟨n-travel D,by omega⟩
  subst n
  have bound : m ≤ 2*(opposite D d i) := by unfold opposite; unfold travel at before; omega
  have early : m ≤ travel D := by unfold opposite at bound; unfold travel; omega
  rw [Function.iterate_add_apply,reflection b h,crossing _ (reverse_corridor h) _ early]
  have nz : opposite D d i ≠ 0 := by unfold opposite; omega
  have a : colour (opposite D d i) (toggle d b i) = colour (d i) (b i) := by
    simp [toggle,colour,nz]
  obtain ⟨lo,cur⟩ := settled d b i (m+travel D) (by unfold travel; omega)
  change (layer (opposite D d) (toggle d b) m i,layer (opposite D d) (toggle d b) (m+1) i) =
    (layer d b (m+travel D) i,layer d b (m+travel D+1) i) ↔ _
  rw [lo,cur,odd_shift,Bool.not_not]
  unfold layer
  rw [a]
  by_cases eq : m = 2*(opposite D d i)
  · have endpt : ¬ (m+travel D + 2*d i < 4*D+3) := by
      unfold opposite at eq
      unfold travel
      omega
    obtain ⟨e,f,_⟩ := band (opposite D d i) (colour (d i) (b i))
    rw [iff_false_intro endpt,eq,e,f]
    simp [tone]
  · have lt : m+travel D + 2*d i < 4*D+3 := by
      unfold opposite at eq bound
      unfold travel
      omega
    have next : m+1 ≤ 2*(opposite D d i) := by omega
    simp [wave,bound,next,alternate,lt]

def finiteState (D n : ℕ) : Pair (path D) :=
  (dynamics (path D))^[n] (scene (path D) Fin.val (fun _ => false) 0)

def infiniteState (n : ℕ) : Pair ray :=
  (dynamics ray)^[n] (scene ray id (fun _ => false) 0)

theorem compare_ray (D : ℕ) (i : Fin (D+1)) (inside : i.val < D)
    (n : ℕ) (before : n + 2*i.val ≤ 4*D+3) :
    probe i (finiteState D n) = probe i.val (infiniteState n) ↔ n + 2*i.val < 4*D+3 := by
  unfold infiniteState
  rw [(exact_criterion ray id (fun _ => false) ray_levels).mpr ray_ahead]
  exact first_difference (fun _ => false) (path_corridor D) i inside n before

theorem finite_window (H R : ℕ) :
    ∃ D, R+1 < D ∧ H < 4*D+1 ∧
      (∀ i : Fin (D+1), i.val ≤ R → ∀ n ≤ H,
        probe i (finiteState D n) = probe i.val (infiniteState n)) ∧
      (∃ i j : Fin (D+1), i.val = 0 ∧ j.val = 1 ∧
        flag (path D) i j (finiteState D (4*D+1)) = false ∧
        flag ray 0 1 (infiniteState (4*D+1)) = true) := by
  let D := R+H+2
  have hd : 2 ≤ D := by unfold D; omega
  refine ⟨D,by unfold D; omega,by unfold D; omega,?_,?_⟩
  · intro i hi n hn
    have u : i.val < D := by unfold D; omega
    have v : n + 2*i.val < 4*D+3 := by unfold D; omega
    exact (compare_ray D i u n v.le).mpr v
  · let i : Fin (D+1) := ⟨0,by omega⟩
    let j : Fin (D+1) := ⟨1,by omega⟩
    refine ⟨i,j,rfl,rfl,?_⟩
    unfold finiteState infiniteState
    rw [window _ (path_corridor D) hd i j rfl rfl _ (by unfold travel; omega),
      (one_switch ray id (fun _ => false) ray_levels ray_ahead 0 1 rfl rfl rfl _).2]
    simp [show 6 ≤ 4*D+1 by omega]

-- A query may examine either half of the history, at any named depth and age.
structure Query where
  past : Bool
  depth : ℕ
  age : ℕ

abbrev Reply := Option (Trit × Trit)
abbrev Source := Query → Reply
abbrev Policy := List Reply → Bool ⊕ Query

def atAge (p : Pair inc) (q : Query) :=
  if q.past then (dynamics inc).symm^[q.age] p else (dynamics inc)^[q.age] p

def onPath (D : ℕ) : Source := fun q =>
  if h : q.depth ≤ D then
    some (probe (⟨q.depth,by omega⟩ : Fin (D+1))
      (atAge (scene (path D) Fin.val (fun _ => false) 0) q))
  else none

def onRay : Source := fun q =>
  some (probe q.depth (atAge (scene ray id (fun _ => false) 0) q))

theorem past (inc : V → E → Prop) (d : E → ℕ) (n : ℕ) :
    (dynamics inc).symm^[n] (scene inc d b 0) =
    flipPair inc ((dynamics inc)^[n] (scene inc d (reverseBits d b) 0)) := by
  induction n with
  | zero => rw [Function.iterate_zero_apply,Function.iterate_zero_apply,← flip_origin]; rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
    rfl

theorem aligned (x : ℕ → Bool) (D : ℕ) (i : Fin (D+1)) (hi : i.val < D) (n : ℕ)
    (hn : n + 2*i.val < 4*D+3) :
    probe i ((dynamics (path D))^[n] (scene (path D) Fin.val (fun e => x e.val) 0)) =
    probe i.val ((dynamics ray)^[n] (scene ray id x 0)) := by
  rw [(exact_criterion ray id x ray_levels).mpr ray_ahead]
  exact (first_difference (fun e => x e.val) (path_corridor D) i hi n hn.le).mpr hn

theorem same_reply (q : Query) (D : ℕ) (large : q.depth + q.age < D) :
    onPath D q = onRay q := by
  have le : q.depth ≤ D := by omega
  let i : Fin (D+1) := ⟨q.depth,by omega⟩
  have hi : i.val < D := by dsimp [i]; omega
  have hn : q.age + 2*i.val < 4*D+3 := by dsimp [i]; omega
  unfold onPath onRay atAge
  rw [dite_eq_left le]
  congr 1
  split
  · rw [past,past]
    exact congrArg Prod.swap (aligned (reverseBits id (fun _ => false)) D i hi q.age hn)
  · exact aligned (fun _ => false) D i hi q.age hn

-- The policy may choose the next query from the entire list of previous replies.
-- The natural number is a proof bound on a halting run, invisible to the policy.
def poll (policy : Policy) (source : Source) (answers : List Reply) : ℕ → Option Bool
  | 0 => none
  | t+1 => match policy answers with
    | .inl v => some v
    | .inr q => poll policy source (source q :: answers) t

theorem same_verdict (policy : Policy) (answers : List Reply) (fuel : ℕ) :
    ∃ B, ∀ D > B, poll policy (onPath D) answers fuel = poll policy onRay answers fuel := by
  induction fuel generalizing answers with
  | zero => exact ⟨0,fun _ _ => rfl⟩
  | succ t ih =>
    cases e : policy answers with
    | inl v => exact ⟨0,fun _ _ => by simp [poll,e]⟩
    | inr q =>
      obtain ⟨B,h⟩ := ih (onRay q :: answers)
      refine ⟨max B (q.depth+q.age),fun D hd => ?_⟩
      simp only [poll,e,same_reply q D (by omega)]
      exact h D (by omega)

def light (s : Source) (n : ℕ) : Bool :=
  match s ⟨false,0,n⟩,s ⟨false,1,n⟩ with
  | some (x,y),some (z,w) => readPair x y z w
  | _,_ => false

def staysOn (s : Source) : Prop := ∀ n ≥ 6, light s n = true

theorem ray_stays_on : staysOn onRay := by
  intro n hn
  change flag ray 0 1 (infiniteState n) = true
  unfold infiniteState
  rw [(one_switch ray id (fun _ => false) ray_levels ray_ahead 0 1 rfl rfl rfl n).2]
  exact decide_eq_true hn

theorem local_history (D : ℕ) (hd : 2 ≤ D) (n : ℕ) (hn : n ≤ 4*D+1) :
    light (onPath D) n = decide (6 ≤ n ∧ n ≤ 4*D) := by
  let i : Fin (D+1) := ⟨0,by omega⟩
  let j : Fin (D+1) := ⟨1,by omega⟩
  unfold light onPath
  simp only [show 0 ≤ D by omega,show 1 ≤ D by omega,dite_eq_left]
  change flag (path D) i j (finiteState D n) = _
  unfold finiteState
  rw [window _ (path_corridor D) hd i j rfl rfl _ (by unfold travel; omega)]
  simp

theorem finite_turns_off (D : ℕ) (hd : 2 ≤ D) : ¬ staysOn (onPath D) := by
  intro lit
  have u := lit (4*D+1) (by omega)
  rw [local_history D hd _ le_rfl] at u
  simp at u

-- Given a bound M on the possible finite depths, how far must a reader watch?
theorem sharp_deadline (M H : ℕ) (hm : 2 ≤ M) :
    (∀ D, 2 ≤ D → D ≤ M → ∃ n ≤ H, light (onPath D) n ≠ light onRay n) ↔
    4*M+1 ≤ H := by
  constructor
  · intro all
    obtain ⟨n,le,diff⟩ := all M hm le_rfl
    by_contra short
    rw [local_history M hm n (by omega)] at diff
    apply diff
    change _ = flag ray 0 1 (infiniteState n)
    unfold infiniteState
    rw [(one_switch ray id (fun _ => false) ray_levels ray_ahead 0 1 rfl rfl rfl n).2]
    simp [show n ≤ 4*M by omega]
  · intro long D hd small
    refine ⟨4*D+1,by omega,?_⟩
    rw [local_history D hd _ le_rfl,ray_stays_on _ (by omega)]
    simp

theorem no_finite_certificate (policy : Policy) (fuel : ℕ)
    (accept : poll policy onRay [] fuel = some true) :
    staysOn onRay ∧ ∃ B, ∀ D > B, ¬ staysOn (onPath D) ∧
      poll policy (onPath D) [] fuel = some true := by
  obtain ⟨B,h⟩ := same_verdict policy [] fuel
  exact ⟨ray_stays_on,max B 1,fun D hd =>
    ⟨finite_turns_off D (by omega),(h D (by omega)).trans accept⟩⟩

end
end DeepThought.PulseEcho
