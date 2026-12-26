import ExchangeRotor

/-! A single change to the older layer can switch on a local reader.
The far field has arbitrary phases but is prepared to alternate. -/
namespace DeepThought.PulseWake
open ExchangePulse ExchangeRotor
open scoped Classical
noncomputable section

-- Layer 0 is the older layer, layer 1 the initial visible one.
def tone (a : Bool) (n : ℕ) : Bool := if n % 2 = 0 then a else !a

def wave (d : ℕ) (a : Bool) (n : ℕ) : Trit :=
  if n ≤ 2*d then some (tone a n)
  else if n = 2*d+1 then some a
  else if n = 2*d+2 then none
  else if n = 2*d+3 then some (!a)
  else some (!(tone a n))

def active (d n : ℕ) : Prop := n+1 = 2*d ∨ n = 2*d+1 ∨ n = 2*d+3

theorem flash_time (d : ℕ) (a : Bool) (n : ℕ) : wave d a n = none ↔ n = 2*d+2 := by
  unfold wave
  split_ifs <;> simp <;> omega

theorem swap_opposites (b : Bool) :
    digit False (some (!b)) (some b) = some b := by simp [digit,Equiv.swap_apply_def]

theorem alternate (a : Bool) (n : ℕ) : tone a (n+1) = !(tone a n) := by
  unfold tone
  split_ifs <;> simp <;> omega

theorem band (d : ℕ) (a : Bool) :
    wave d a (2*d) = some a ∧ wave d a (2*d+1) = some a ∧
    wave d a (2*d+2) = none ∧ wave d a (2*d+3) = some (!a) ∧
    wave d a (2*d+4) = some (!a) ∧ wave d a (2*d+5) = some a := by
  simp [wave,tone,Nat.add_mod]

theorem wave_step (d : ℕ) (a : Bool) (n : ℕ) :
    digit (active d n) (wave d a (n+1)) (wave d a n) = wave d a (n+2) := by
  by_cases lo : n+2 ≤ 2*d
  · have f : ¬ active d n := by unfold active; omega
    rw [show active d n = False from propext (iff_false_intro f)]
    simp only [wave,ite_eq_left lo,ite_eq_left (show n+1 ≤ 2*d by omega),
      ite_eq_left (show n ≤ 2*d by omega),alternate,Bool.not_not,swap_opposites]
  by_cases hi : 2*d+3 < n
  · have f : ¬ active d n := by unfold active; omega
    have last (k : ℕ) (hk : 2*d+3 < k) : wave d a k = some (!(tone a k)) := by
      unfold wave
      split_ifs <;> first | rfl | omega
    rw [show active d n = False from propext (iff_false_intro f),
      last _ hi,last _ (by omega),last _ (by omega),alternate,alternate,alternate]
    rw [swap_opposites,Bool.not_not]
  have key : n+1 = 2*d ∨ n = 2*d ∨ n = 2*d+1 ∨ n = 2*d+2 ∨ n = 2*d+3 := by omega
  obtain ⟨w0,w1,w2,w3,w4,w5⟩ := band d a
  rcases key with e|rfl|rfl|rfl|rfl
  · have x : wave d a n = some (!a) := by
      simp [wave,tone,show n ≤ 2*d by omega,show n%2 ≠ 0 by omega]
    rw [show n+2 = 2*d+1 by omega,e,x,w0,w1]
    simp [digit,active,e]
  · rw [w0,w1,w2]
    simp [digit,active]
  · rw [w1,w2,w3]
    simp [digit,active]
  · rw [w2,w3,w4]
    simp [digit,active]
    omega
  · rw [w3,w4,w5]
    simp [digit,active]

variable {V E : Type} (inc : V → E → Prop) (dist : E → ℕ)

def near (i j : E) := ∃ v, inc v i ∧ inc v j

structure Levels : Prop where
  present : ∀ i, ∃ v, inc v i
  short : ∀ i j, near inc i j → dist j ≤ dist i + 1
  previous : ∀ i, 0 < dist i → ∃ j, near inc i j ∧ dist j + 1 = dist i

def ahead (i : E) := ∃ j, near inc i j ∧ dist j = dist i + 1

-- Every visible bit is arbitrary. At distance zero change only its older copy.
def colour (d : ℕ) (b : Bool) := if d = 0 then b else !b
variable (b : E → Bool)
def layer (n : ℕ) : Layer E := fun i => wave (dist i) (colour (dist i) (b i)) n

theorem initial (i : E) :
    layer dist b 0 i = some (colour (dist i) (b i)) ∧ layer dist b 1 i = some (b i) := by
  cases e : dist i <;> simp [layer,e,wave,colour,tone]

theorem blanks (n : ℕ) (i : E) :
    layer dist b (n+1) i = none ↔ n = 2*dist i+1 := by
  unfold layer
  rw [flash_time]
  omega

theorem valid (n : ℕ) : legal inc (layer dist b n) (layer dist b (n+1)) := by
  rintro v ⟨i,_,a⟩ ⟨j,_,c⟩
  unfold layer at a c
  rw [flash_time] at a c
  omega

def scene (n : ℕ) : Pair inc := ⟨(_, _),valid inc dist b n⟩

theorem blocked (h : Levels inc dist) (i : E) (n : ℕ) :
    block inc (layer dist b (n+1)) i ↔
      n+1 = 2*dist i ∨ n = 2*dist i+1 ∨ (n = 2*dist i+3 ∧ ahead inc dist i) := by
  constructor
  · rintro ⟨v,hi,j,hj,x⟩
    rw [blanks] at x
    have le := h.short i j ⟨v,hi,hj⟩
    have ge := h.short j i ⟨v,hj,hi⟩
    by_cases g : dist j = dist i + 1
    · exact .inr (.inr ⟨by omega,j,⟨v,hi,hj⟩,g⟩)
    · omega
  · rintro (a|a|⟨a,j,⟨v,hi,hj⟩,e⟩)
    · obtain ⟨j,⟨v,hi,hj⟩,e⟩ := h.previous i (by omega)
      exact ⟨v,hi,j,hj,(blanks dist b n j).mpr (by omega)⟩
    · obtain ⟨v,hi⟩ := h.present i
      exact ⟨v,hi,i,hi,(blanks dist b n i).mpr a⟩
    · exact ⟨v,hi,j,hj,(blanks dist b n j).mpr (by omega)⟩

theorem local_step (h : Levels inc dist) (n : ℕ) (i : E)
    (support : n = 2*dist i+3 → ahead inc dist i) :
    turn inc (layer dist b (n+1)) (layer dist b n) i = layer dist b (n+2) i := by
  have k : block inc (layer dist b (n+1)) i ↔ active (dist i) n := by
    rw [blocked inc dist b h]
    unfold active
    tauto
  unfold turn
  rw [k]
  exact wave_step _ _ _

theorem terminal (h : Levels inc dist) (i : E) (dead : ¬ahead inc dist i) :
    turn inc (layer dist b (2*dist i+4)) (layer dist b (2*dist i+3)) i = none ∧
    layer dist b (2*dist i+5) i ≠ none := by
  let a := colour (dist i) (b i)
  obtain ⟨_,_,_,k,l,m⟩ := band (dist i) a
  have f : ¬block inc (layer dist b (2*dist i+4)) i := by
    rw [blocked inc dist b h i (2*dist i+3)]
    simp [dead]
    omega
  constructor
  · unfold turn
    rw [show block inc (layer dist b (2*dist i+4)) i = False from propext (iff_false_intro f)]
    unfold layer
    rw [k,l]
    simp [digit]
  · unfold layer
    rw [m]
    simp

theorem follows_until (h : Levels inc dist) (n : ℕ)
    (support : ∀ i, 2*dist i+3 < n → ahead inc dist i) :
    (dynamics inc)^[n] (scene inc dist b 0) = scene inc dist b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih (fun i e => support i (by omega))]
    apply Subtype.ext
    refine Prod.ext rfl ?_
    funext i
    exact local_step inc dist b h n i (fun _ => support i (by omega))

theorem first_echo (h : Levels inc dist) (i : E) (dead : ¬ahead inc dist i)
    (first : ∀ j, dist j < dist i → ahead inc dist j) :
    ((dynamics inc)^[2*dist i+4] (scene inc dist b 0)).val.2 i = none := by
  rw [Function.iterate_succ_apply',
    follows_until inc dist b h (2*dist i+3) (fun j e => first j (by omega))]
  exact (terminal inc dist b h i dead).1

theorem exact_criterion (h : Levels inc dist) :
    (∀ n, (dynamics inc)^[n] (scene inc dist b 0) = scene inc dist b n) ↔
      ∀ i, ahead inc dist i := by
  constructor
  · intro eq i
    by_contra fail
    obtain ⟨a,c⟩ := terminal inc dist b h i fail
    have e := eq (2*dist i+3+1)
    rw [Function.iterate_succ_apply',eq] at e
    have l := congrArg (fun z : Pair inc => z.val.2 i) e
    exact c (l.symm.trans a)
  · exact fun ok n => follows_until inc dist b h n (fun i _ => ok i)

theorem settled (i : E) (n : ℕ) (hn : 2*dist i+4 ≤ n) :
    layer dist b n i = some (!(tone (colour (dist i) (b i)) n)) ∧
    layer dist b (n+1) i = some (tone (colour (dist i) (b i)) n) := by
  have last (k : ℕ) (hk : n ≤ k) :
      layer dist b k i = some (!(tone (colour (dist i) (b i)) k)) := by
    unfold layer wave
    split_ifs <;> first | rfl | omega
  rw [last n le_rfl,last (n+1) (by omega),alternate,Bool.not_not]
  exact ⟨rfl,rfl⟩

-- A reader samples two consecutive layers at just two slots.
def live (x y : Trit) : Bool :=
  match x, y with
  | some a, some c => a != c
  | _, _ => false

def readPair (x y z w : Trit) : Bool := live x y && live z w && (y != w)

def flag (i j : E) (p : Pair inc) : Bool :=
  readPair (p.val.1 i) (p.val.2 i) (p.val.1 j) (p.val.2 j)

theorem schedule (i j : E) (hi : dist i = 0) (hj : dist j = 1) (n : ℕ) :
    flag inc i j (scene inc dist b n) = (decide (6 ≤ n) && (b i == b j)) := by
  change readPair (layer dist b n i) (layer dist b (n+1) i)
    (layer dist b n j) (layer dist b (n+1) j) = _
  by_cases hr : 6 ≤ n
  · obtain ⟨a,c⟩ := settled dist b i n (by omega)
    obtain ⟨d,e⟩ := settled dist b j n (by omega)
    rw [a,c,d,e]
    cases xi : b i <;> cases xj : b j <;>
      simp [readPair,live,colour,hi,hj,hr,tone]
  · have bound : n ≤ 5 := by omega
    interval_cases n <;> simp [readPair,live,layer,wave,tone,colour,hi,hj]

theorem flip_flag (i j : E) (p : Pair inc) :
    flag inc i j (flipPair inc p) = flag inc i j p := by
  have e : ∀ x y z w, readPair y x w z = readPair x y z w := by decide
  exact e _ _ _ _

def reverseBits (i : E) := colour (dist i) (b i)

theorem flip_origin : flipPair inc (scene inc dist b 0) =
    scene inc dist (reverseBits dist b) 0 := by
  apply Subtype.ext
  change (layer dist b 1,layer dist b 0) = (layer dist (reverseBits dist b) 0,
    layer dist (reverseBits dist b) 1)
  apply Prod.ext
  · funext i
    dsimp only
    rw [(initial dist b i).2,(initial dist (reverseBits dist b) i).1]
    unfold reverseBits colour
    split <;> simp
  · funext i
    dsimp only
    rw [(initial dist b i).1,(initial dist (reverseBits dist b) i).2]
    rfl

theorem backwards (h : Levels inc dist) (ok : ∀ i, ahead inc dist i) (n : ℕ) :
    (dynamics inc).symm^[n] (scene inc dist b 0) =
    flipPair inc (scene inc dist (reverseBits dist b) n) := by
  have path := (exact_criterion inc dist (reverseBits dist b) h).mpr ok
  rw [← path]
  induction n with
  | zero => rw [Function.iterate_zero_apply,Function.iterate_zero_apply,← flip_origin]; rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
    rfl

theorem one_switch (h : Levels inc dist) (ok : ∀ i, ahead inc dist i)
    (i j : E) (hi : dist i = 0) (hj : dist j = 1) (same : b i = b j) (n : ℕ) :
    flag inc i j ((dynamics inc).symm^[n] (scene inc dist b 0)) = false ∧
    flag inc i j ((dynamics inc)^[n] (scene inc dist b 0)) = decide (6 ≤ n) := by
  rw [backwards inc dist b h ok,flip_flag,(exact_criterion inc dist b h).mpr ok,
    schedule inc dist _ i j hi hj,schedule inc dist _ i j hi hj]
  simp [reverseBits,colour,hi,hj,same]

def ray (v i : ℕ) := v = i ∨ v = i+1

theorem ray_levels : Levels ray id := by
  refine ⟨fun i => ⟨i,.inl rfl⟩,?_,?_⟩
  · rintro i j ⟨v,hi,hj⟩
    unfold ray at hi hj
    simp only [id]
    omega
  · intro i hi
    simp only [id] at *
    exact ⟨i-1,⟨i,.inl rfl,.inr (by omega)⟩,by omega⟩

theorem ray_ahead (i : ℕ) : ahead ray id i :=
  ⟨i+1,⟨i+1,.inr rfl,.inl rfl⟩,rfl⟩

-- The location of a blank in one of the two layers dates the forward orbit.
theorem ray_age (x y : ℕ → Bool) (n m : ℕ)
    (e : (dynamics ray)^[n] (scene ray id x 0) = (dynamics ray)^[m] (scene ray id y 0)) :
    n = m := by
  rw [(exact_criterion ray id x ray_levels).mpr ray_ahead,
      (exact_criterion ray id y ray_levels).mpr ray_ahead] at e
  have dates (i : ℕ) : (n = 2*i+2 ↔ m = 2*i+2) ∧ (n = 2*i+1 ↔ m = 2*i+1) := by
    have u : layer id x n i = layer id y m i := congrArg (fun z : Pair ray => z.val.1 i) e
    have v : layer id x (n+1) i = layer id y (m+1) i := congrArg (fun z : Pair ray => z.val.2 i) e
    have a := blanks id x n i
    rw [v,blanks] at a
    have c := flash_time i (colour i (x i)) n
    change layer id x n i = none ↔ _ at c
    rw [u] at c
    unfold layer at c
    rw [flash_time] at c
    exact ⟨c.symm,a.symm⟩
  have r := dates ((n-1)/2)
  have s := dates ((m-1)/2)
  omega

-- Control with the same present layer and no seeds.
def quiet : Pair inc :=
  ⟨(fun i => some (!(b i)), fun i => some (b i)),by simp [legal,hole]⟩

theorem quiet_step :
    dynamics inc (quiet inc b) = quiet inc (fun i => !(b i)) := by
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · funext i
    simp [quiet,dynamics,step]
  · funext i
    change digit (block inc (fun k => some (b k)) i) (some (b i)) (some (!(b i))) = some (!(b i))
    have h : ¬block inc (fun k => some (b k)) i := by simp [block,hole]
    rw [show block inc (fun k => some (b k)) i = False from propext (iff_false_intro h)]
    simpa only [Bool.not_not] using swap_opposites (!(b i))

theorem quiet_stays (i j : E) (same : b i = b j) (n : ℕ) :
    flag inc i j ((dynamics inc)^[n] (quiet inc b)) = false := by
  induction n generalizing b with
  | zero => simp [flag,readPair,quiet,same]
  | succ n ih =>
    rw [Function.iterate_succ_apply,quiet_step]
    exact ih _ (by rw [same])

theorem one_edit (bits : ℕ → Bool) :
    (scene ray id bits 0).val.2 = (quiet ray bits).val.2 ∧
    ∀ i, (scene ray id bits 0).val.1 i ≠ (quiet ray bits).val.1 i ↔ i = 0 := by
  constructor
  · funext i
    exact (initial id bits i).2
  · intro i
    change layer id bits 0 i ≠ some (!(bits i)) ↔ _
    rw [(initial id bits i).1]
    by_cases h : i = 0 <;> simp [colour,h]

-- The controller reads the current pair alone. Neither time nor distance is an input.
variable {W : Type} (P : Equiv.Perm W)
def motor (i j : E) : Equiv.Perm (Pair inc × W) :=
  coupled P (dynamics inc) (fun z => ((flag inc i j z,false),(false,true)))

theorem motor_step (i j : E) (p : Pair inc) (w : W) :
    motor inc P i j (p,w) =
    (dynamics inc p, if flag inc i j p then P w else w) := by
  change (dynamics inc p, drive P (flag inc i j p,false) (false,true) w) = _
  cases flag inc i j p <;> rfl

theorem run (h : Levels inc dist) (ok : ∀ k, ahead inc dist k)
    (i j : E) (hi : dist i = 0) (hj : dist j = 1) (same : b i = b j) (w : W) (n : ℕ) :
    (motor inc P i j)^[n] (scene inc dist b 0,w) =
    (scene inc dist b n, P^[n-6] w) := by
  have path := (exact_criterion inc dist b h).mpr ok
  induction n with
  | zero => rfl
  | succ n ih =>
    have adv := path (n+1)
    rw [Function.iterate_succ_apply',path] at adv
    rw [Function.iterate_succ_apply',ih,motor_step,adv,schedule inc dist b i j hi hj n]
    by_cases hn : 6 ≤ n
    · rw [show n+1-6 = n-6+1 by omega,Function.iterate_succ_apply']
      simp [hn,same]
    · rw [show n+1-6 = 0 by omega,show n-6 = 0 by omega]
      simp [hn]

theorem write_ray (bits : ℕ → Bool) (same : bits 0 = bits 1) (x : Tape) (n : ℕ) :
    (motor ray writer 0 1)^[n] (scene ray id bits 0,(0,x)) =
    (scene ray id bits n,((↑(n-6 : ℕ) : ℤ),segment x (n-6 : ℕ))) := by
  rw [run ray id bits writer ray_levels ray_ahead 0 1 rfl rfl same,archive]

end
end DeepThought.PulseWake
