import ExchangePulse

namespace DeepThought.ExchangeRotor
open ExchangePulse
open scoped Classical
noncomputable section

abbrev Flags := Bool × Bool

def val (b : Bool) : ℤ := if b then 1 else 0
def level (x : Flags) := val x.1 - val x.2
def tick (x y : Flags) := val x.1 * val y.2 - val x.2 * val y.1

theorem reverse (x y : Flags) : tick x y = -tick y x := by
  unfold tick
  ring

def admissible (x y : Flags) : Bool := !((x.1 && y.1) || (x.2 && y.2))

theorem cost (x y : Flags) : admissible x y → 3 * tick x y ≤ 1 + level x - level y := by
  decide +revert

theorem tight (x y : Flags) :
    3 * tick x y = 1 + level x - level y ↔
      (x = (false,false) ∧ y = (true,false)) ∨
      (x = (true,false) ∧ y = (false,true)) ∨
      (x = (false,true) ∧ y = (false,false)) := by
  decide +revert

theorem rate (f : ℕ → Flags) (ok : ∀ i, admissible (f i) (f (i+1))) (n : ℕ) :
    3 * (∑ k ∈ Finset.range n, tick (f k) (f (k+1))) ≤
      n + level (f 0) - level (f n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Nat.cast_succ]
    linarith [cost (f n) (f (n+1)) (ok n)]

theorem cycle_bound (f : ℕ → Flags) (ok : ∀ i, admissible (f i) (f (i+1))) (n : ℕ) (h : f n = f 0) :
    3 * (∑ k ∈ Finset.range n, tick (f k) (f (k+1))) ≤ (n : ℤ) := by
  simpa [h] using rate f ok n

-- No antisymmetric current on a binary readout has this capacity.
theorem binary (j : Bool → Bool → ℤ) (h : ∀ x y, j x y = -j y x)
    (f : ℕ → Bool) (n : ℕ) :
    ∑ k ∈ Finset.range n, j (f k) (f (k+1)) = j (f 0) (f n) := by
  have zz (x : Bool) : j x x = 0 := by linarith [h x x]
  have add (x y z : Bool) : j x y + j y z = j x z := by
    cases x <;> cases y <;> cases z <;> simp [zz] <;> linarith [h true false]
  induction n with
  | zero => simp [zz]
  | succ n ih => rw [Finset.sum_range_succ,ih,add]

variable {V E : Type} (a b : E → V)
def touches (v : V) (i : E) := v = a i ∨ v = b i
def apart (i j : E) := ∀ v, touches a b v i → ¬touches a b v j

theorem need_two (x y : Layer E) (h : legal (touches a b) x y)
    (u v : V) (left : hole (touches a b) x u) (right : hole (touches a b) y v) :
    ∃ i j, apart a b i j := by
  obtain ⟨i,_,hi⟩ := left
  obtain ⟨j,_,hj⟩ := right
  exact ⟨i,j,fun w e d => h w ⟨i,e,hi⟩ ⟨j,d,hj⟩⟩

-- The late class is the union of all edges disjoint from a chosen edge.
def shade (i : E) (v : V) : Bool := decide (∃ j, touches a b v j ∧ apart a b i j)

def supported (c : V → Bool) := ∀ v i, touches a b v i →
  ∃ j, touches a b v j ∧ c (a j) = c v ∧ c (b j) = c v

theorem early (i : E) (v : V) (e : touches a b v i) : shade a b i v = false := by
  simp only [shade,decide_eq_false_iff_not]
  rintro ⟨j,d,sep⟩
  exact sep v e d

theorem late (i j : E) (h : apart a b i j) (v : V) (e : touches a b v j) :
    shade a b i v = true := by
  exact decide_eq_true ⟨j,e,h⟩

theorem support (i : E) : supported a b (shade a b i) := by
  intro v k vk
  by_cases q : ∃ j, touches a b v j ∧ apart a b i j
  · obtain ⟨j,e,h⟩ := q
    exact ⟨j,e,by rw [late a b i j h v e, late a b i j h _ (.inl rfl)],
      by rw [late a b i j h v e,late a b i j h _ (.inr rfl)]⟩
  have f : shade a b i v = false := by simp [shade,q]
  rw [f]
  by_cases vi : touches a b v i
  · exact ⟨i,vi,early a b i _ (.inl rfl),early a b i _ (.inr rfl)⟩
  have meet : ¬apart a b i k := fun h => q ⟨k,vk,h⟩
  unfold apart at meet
  push Not at meet
  obtain ⟨w,wi,wk⟩ := meet
  have ne : v ≠ w := by intro eq; exact vi (eq.symm ▸ wi)
  refine ⟨k,vk,?_⟩
  have g := early a b i w wi
  rcases vk with e|e <;> rcases wk with d|d <;> grind

-- False leads. True follows one step later. The hidden bit seed
-- may be chosen independently for every edge.
def flash (c : Bool) (t : Fin 6) : Bool :=
  if c then ![false,false,true,false,false,true] t
  else ![false,true,false,false,true,false] t

def track (c d bit : Bool) (t : Fin 6) : Trit :=
  let p : Trit :=
    if c = d then
      if c then ![some false,some false,none,some true,some true,none] t
      else ![some false,none,some true,some true,none,some false] t
    else ![some false,some true,some true,some false,some true,some true] t
  p.map (fun z => xor z bit)

theorem missing (c d k : Bool) (t : Fin 6) :
    track c d k t = none ↔ c = d ∧ flash c t = true := by
  decide +revert

theorem separated (c : Bool) (t : Fin 6) : flash c t = true → flash c (t+1) = false := by
  decide +revert

-- The slot truth table is checked by the kernel over all six phases.
theorem slot (c d k : Bool) (t : Fin 6) :
    digit (flash c (t+1) = true ∨ flash d (t+1) = true)
      (track c d k (t+1)) (track c d k t) = track c d k (t+1+1) := by
  cases c <;> cases d <;> cases k <;> fin_cases t <;>
    norm_num [digit,track,flash,Fin.add_def,Equiv.swap_apply_def]

variable (c : V → Bool) (seed : E → Bool)
def field (t : Fin 6) : Layer E := fun i => track (c (a i)) (c (b i)) (seed i) t

theorem realizes (h : supported a b c) (t : Fin 6) (v : V) (i : E)
    (e : touches a b v i) :
    hole (touches a b) (field a b c seed t) v ↔ flash (c v) t = true := by
  constructor
  · rintro ⟨j,f,z⟩
    obtain ⟨eq,u⟩ := (missing _ _ _ _).mp z
    rcases f with rfl|rfl
    · exact u
    · rw [← eq]; exact u
  · intro u
    obtain ⟨j,f,h1,h2⟩ := h v i e
    refine ⟨j,f,(missing _ _ _ _).mpr ?_⟩
    exact ⟨h1.trans h2.symm,by rw [h1]; exact u⟩

theorem layers_legal (h : supported a b c) (t : Fin 6) :
    legal (touches a b) (field a b c seed t) (field a b c seed (t+1)) := by
  intro v old next
  obtain ⟨i,e,z0⟩ := old
  obtain ⟨j,f,z⟩ := next
  have p := (realizes a b c seed h t v i e).mp
  have q := (realizes a b c seed h (t+1) v j f).mp ⟨j,f,z⟩
  rw [separated _ _ (p ⟨i,e,z0⟩)] at q
  contradiction

theorem trajectory (h : supported a b c) (t : Fin 6) :
    turn (touches a b) (field a b c seed (t+1)) (field a b c seed t) =
      field a b c seed (t+1+1) := by
  funext i
  have u := realizes a b c seed h (t+1) (a i) i (.inl rfl)
  have v := realizes a b c seed h (t+1) (b i) i (.inr rfl)
  have e : block (touches a b) (field a b c seed (t+1)) i ↔
      flash (c (a i)) (t+1) = true ∨ flash (c (b i)) (t+1) = true := by
    simp [block,touches,or_and_right,exists_or,u,v]
  unfold turn
  rw [e]
  exact slot _ _ _ _

def flags (u v : V) (x : Layer E) : Flags :=
  (decide (hole (touches a b) x u), decide (hole (touches a b) x v))

def dial (t : Fin 6) : Flags := (flash false t,flash true t)

theorem reading (i j : E) (h : apart a b i j) (t : Fin 6) :
    flags a b (a i) (a j) (field a b (shade a b i) seed t) = dial t := by
  have k := support a b i
  have u := realizes a b _ seed k t (a i) i (.inl rfl)
  have v := realizes a b _ seed k t (a j) j (.inl rfl)
  rw [early a b i _ (.inl rfl)] at u
  rw [late a b i j h _ (.inl rfl)] at v
  simp [flags,u,v,dial]

theorem cadence (t : Fin 6) :
    tick (dial t) (dial (t+1)) = if t = 1 ∨ t = 4 then 1 else 0 := by
  decide +revert

theorem extra_phase (d k : Bool) (t : Fin 6) :
    track d d k t ≠ none → track d d k (t+3) ≠ track d d k t := by
  decide +revert

-- A step of any reversible program, controlled only by two flag pairs.
variable {W Q : Type} (P : Equiv.Perm W)
def drive (x y : Flags) : Equiv.Perm W :=
  if tick x y = 1 then P else if tick x y = -1 then P.symm else Equiv.refl W

theorem drive_back (x y : Flags) : drive P y x = (drive P x y).symm := by
  simp only [drive,reverse y x]
  split_ifs <;> first | rfl | omega

theorem every_three (t : Fin 6) (w : W) :
    drive P (dial (t+2)) (dial (t+3))
      (drive P (dial (t+1)) (dial (t+2)) (drive P (dial t) (dial (t+1)) w)) = P w := by
  fin_cases t <;> rfl

def coupled (T : Equiv.Perm Q) (read : Q → Flags × Flags) : Equiv.Perm (Q × W) where
  toFun z := (T z.1, drive P (read z.1).1 (read z.1).2 z.2)
  invFun z := (T.symm z.1, drive P (read (T.symm z.1)).2 (read (T.symm z.1)).1 z.2)
  left_inv z := by
    simp only [Equiv.symm_apply_apply]
    rw [drive_back P (read z.1).1 (read z.1).2]
    simp
  right_inv z := by
    simp only [Equiv.apply_symm_apply]
    rw [drive_back P (read (T.symm z.1)).1 (read (T.symm z.1)).2]
    simp

-- Tape cells have a source and an archive lane. No symbol is discarded.
abbrev Tape := ℤ → Trit × Trit
def cross (k : ℤ) (x : Tape) : Tape :=
  fun i => if i = k then (x i).swap else x i

theorem uncross (k : ℤ) : Function.Involutive (cross k) := by
  intro x
  funext i
  by_cases e : i = k <;> simp [cross,e]

def writer : Equiv.Perm (ℤ × Tape) where
  toFun z := (z.1+1,cross z.1 z.2)
  invFun z := (z.1-1,cross (z.1-1) z.2)
  left_inv z := by simp [uncross _ _]
  right_inv z := by simp [uncross _ _]

def segment (x : Tape) (k : ℤ) : Tape :=
  fun i => if (i < 0 ∧ k ≤ i) ∨ (0 ≤ i ∧ i < k) then (x i).swap else x i

theorem archive_step (x : Tape) (k : ℤ) :
    writer (k,segment x k) = (k+1,segment x (k+1)) := by
  refine Prod.ext rfl ?_
  change cross k (segment x k) = segment x (k+1)
  funext i
  unfold cross segment
  split_ifs <;> first | rfl | omega

theorem archive (x : Tape) (n : ℕ) :
    (writer^[n]) (0,x) = ((n : ℤ),segment x n) := by
  induction n with
  | zero =>
    have h : segment x 0 = x := by
      funext i
      unfold segment
      split_ifs <;> first | rfl | omega
    simp [h]
  | succ n ih => rw [Function.iterate_succ_apply',ih,archive_step,Nat.cast_succ]

-- Connect the actual two-layer permutation to the programme, then to
-- the tape. The phase t indexes a proof of the orbit, never the update.
def scene (i : E) (t : Fin 6) : Pair (touches a b) :=
  ⟨(field a b (shade a b i) seed t,field a b (shade a b i) seed (t+1)),
    layers_legal a b _ seed (support a b i) t⟩

def machine (i j : E) := coupled P (dynamics (touches a b))
  (fun q => (flags a b (a i) (a j) q.val.1, flags a b (a i) (a j) q.val.2))

theorem advance_one (i j : E) (h : apart a b i j) (t : Fin 6) (w : W) :
    machine a b P i j (scene a b seed i t,w) =
      (scene a b seed i (t+1),drive P (dial t) (dial (t+1)) w) := by
  apply Prod.ext
  · apply Subtype.ext
    exact Prod.ext rfl (trajectory a b _ seed (support a b i) t)
  · change drive P (flags a b (a i) (a j) (field a b (shade a b i) seed t))
      (flags a b (a i) (a j) (field a b (shade a b i) seed (t+1))) w = _
    rw [reading a b seed i j h,reading a b seed i j h]

theorem advance_three (i j : E) (h : apart a b i j) (t : Fin 6) (w : W) :
    ((machine a b P i j)^[3]) (scene a b seed i t,w) =
      (scene a b seed i (t+3),P w) := by
  simp only [Function.iterate_succ_apply',Function.iterate_zero_apply,
    advance_one a b seed P i j h]
  rw [show t + 1 + 1 + 1 = t + 3 by decide +revert,
      show t + 1 + 1 = t + 2 by decide +revert,every_three]

theorem run (i j : E) (h : apart a b i j) (t : Fin 6) (w : W) (n : ℕ) :
    ∃ u : Fin 6, ((machine a b P i j)^[3*n]) (scene a b seed i t,w) =
      (scene a b seed i u, (P^[n]) w) := by
  induction n with
  | zero => exact ⟨t,by simp⟩
  | succ n ih =>
    obtain ⟨u,e⟩ := ih
    refine ⟨u+3,?_⟩
    rw [Nat.mul_succ,add_comm,Function.iterate_add_apply,e,
      advance_three a b seed P i j h,Function.iterate_succ_apply']

theorem growing_record (i j : E) (h : apart a b i j) (t : Fin 6) (x : Tape) (n : ℕ) :
    (((machine a b writer i j)^[3*n]) (scene a b seed i t,0,x)).2 =
      ((n : ℤ),segment x n) := by
  obtain ⟨u,e⟩ := run a b seed writer i j h t (0,x) n
  rw [e]
  exact archive x n

-- A three-step return of the raw layers would require a bit to
-- equal its complement at each slot witnessing a blank.
theorem no_raw_three (inc : V → E → Prop) (x y z : Layer E)
    (h : legal inc x y) (f : turn inc y x = z) (g : turn inc x z = y)
    (v : V) : ¬ hole inc x v := by
  rintro ⟨i,e,d⟩
  have bx : block inc x i := ⟨v,e,i,e,d⟩
  have by0 : ¬ block inc y i := by
    rintro ⟨u,k,bad⟩
    exact h u ⟨i,k,d⟩ bad
  have ny : y i ≠ none := fun r => h v ⟨i,e,d⟩ ⟨i,e,r⟩
  have same : z i = y i := by
    rw [← f]
    simp [turn,digit,by0,d]
  have t := congrFun g i
  cases k : y i with
  | none => exact ny k
  | some bit => cases bit <;> simp [turn,digit,bx,same,k] at t

end
end DeepThought.ExchangeRotor
