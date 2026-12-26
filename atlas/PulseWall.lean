import ExchangeRotor
import PulseRigidity

/-!
A locally protected clock in the two-layer exchange rule.
All ambient edges, layers and exterior updates use the original permutation.
-/
namespace DeepThought.PulseWall
open ExchangePulse PulseRigidity PulseRigidity.Tag ExchangeRotor
open scoped Classical
noncomputable section

variable {V E : Type} {inc : V → E → Prop}

def inside (inc : V → E → Prop) (s : V → Prop) (i : E) :=
  ∀ w, inc w i → s w

def allowed (p : Bool) (a : Tag) : Prop := a ≠ if p then old else now

def Wall (inc : V → E → Prop) (s : V → Prop) (p : Bool) (z : Pair inc) :=
  ∀ u, s u → ∀ a, allowed p a →
    ∃ i, inc u i ∧ inside inc s i ∧ symbol inc i z = a

theorem now_iff (z : Pair inc) (i : E) (v : V) (e : inc v i) :
    symbol inc i z = now ↔ z.val.2 i = none := by
  have h := z.property v
  unfold symbol
  cases a : z.val.1 i <;> cases b : z.val.2 i
  · exact (h ⟨i,e,a⟩ ⟨i,e,b⟩).elim
  all_goals simp [encode]
  split <;> simp

theorem local_update (z : Pair inc) (i : E) (p : Bool) {v : V} (hv : inc v i)
    (b : block inc z.val.2 i ↔ p = true) :
    symbol inc i (dynamics inc z) = update (symbol inc i z) p := by
  change encode (z.val.2 i) (digit (block inc z.val.2 i) (z.val.2 i) (z.val.1 i)) = _
  rw [b]
  apply quotient_rule
  · intro a
    apply Bool.eq_false_iff.mpr
    intro hp
    obtain ⟨w,h,k⟩ := b.mpr hp
    exact z.property w ⟨i,h,a⟩ k
  · intro a
    exact b.mp ⟨v,hv,i,hv,a⟩

theorem lit {s : V → Prop} {p : Bool} {z : Pair inc}
    (h : Wall inc s p z) {u : V} (hu : s u) :
    hole inc z.val.2 u ↔ p = true := by
  cases p with
  | true =>
    obtain ⟨i,hi,_,a⟩ := h u hu now (by simp [allowed])
    exact iff_of_true ⟨i,hi,(now_iff z i u hi).mp a⟩ rfl
  | false =>
    obtain ⟨i,hi,_,a⟩ := h u hu old (by simp [allowed])
    have k : z.val.1 i = none := by
      unfold symbol at a
      cases f : z.val.1 i <;> cases g : z.val.2 i <;> simp [encode,f,g] at a ⊢
      split at a <;> contradiction
    exact iff_of_false (z.property u ⟨i,hi,k⟩) (by decide)

theorem cover (p : Bool) (a : Tag) (h : allowed (!p) a) :
    ∃ b, allowed p b ∧ update b p = a := by
  cases p <;> cases a <;> simp [allowed] at h
  · exact ⟨same,by simp [allowed],rfl⟩
  · exact ⟨old,by simp [allowed],rfl⟩
  · exact ⟨diff,by simp [allowed],rfl⟩
  · exact ⟨now,by simp [allowed],rfl⟩
  · exact ⟨diff,by simp [allowed],rfl⟩
  · exact ⟨same,by simp [allowed],rfl⟩

theorem retain {s : V → Prop} {p : Bool} {z : Pair inc}
    (h : Wall inc s p z) : Wall inc s (!p) (dynamics inc z) := by
  intro u hu a ha
  obtain ⟨b,hb,k⟩ := cover p a ha
  obtain ⟨i,hi,m,r⟩ := h u hu b hb
  refine ⟨i,hi,m,?_⟩
  have t : block inc z.val.2 i ↔ p = true := by
    constructor
    · rintro ⟨v,hv,f⟩
      exact (lit h (m v hv)).mp f
    · exact fun hp => ⟨u,hi,(lit h hu).mpr hp⟩
  rw [local_update z i p hi t,r,k]

-- The minimum degree is a consequence of three witnessed flashes.
-- No tag coverage is assumed for this direction.
def twice (inc : V → E → Prop) (z : Pair inc) := dynamics inc (dynamics inc z)

theorem slot_rest {u : V} {i : E} (hi : inc u i) {z : Pair inc}
    (a : symbol inc i z = now) : symbol inc i (twice inc z) = same := by
  have upd (q : Pair inc) := local_update q i (decide (block inc q.val.2 i)) hi
    (by simp)
  unfold twice
  rw [upd,upd,a]
  rfl

theorem third_flash {u : V} {i : E} (hi : inc u i) {z : Pair inc}
    (a : symbol inc i z = now) (h : hole inc (twice inc z).val.2 u) :
    symbol inc i (twice inc (twice inc z)) ≠ now := by
  have k := slot_rest hi a
  have b : block inc (twice inc z).val.2 i := ⟨u,hi,h⟩
  have upd (q : Pair inc) := local_update q i (decide (block inc q.val.2 i)) hi
    (by simp)
  change symbol inc i (dynamics inc (dynamics inc (twice inc z))) ≠ now
  rw [upd,upd,k,decide_eq_true b]
  change update diff _ ≠ now
  simp [update]
  split <;> simp

def witness (inc : V → E → Prop) (s : V → Prop) (u : V) (z : Pair inc) :=
  ∃ i, inc u i ∧ inside inc s i ∧ symbol inc i z = now

theorem three_slots {s : V → Prop} {u : V} {z : Pair inc}
    (a : witness inc s u z) (b : witness inc s u (twice inc z))
    (c : witness inc s u (twice inc (twice inc z))) :
    ∃ i j k, (inc u i ∧ inside inc s i) ∧ (inc u j ∧ inside inc s j) ∧
      (inc u k ∧ inside inc s k) ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  obtain ⟨i,ei,si,ai⟩ := a
  obtain ⟨j,ej,sj,aj⟩ := b
  obtain ⟨k,ek,sk,ak⟩ := c
  refine ⟨i,j,k,⟨ei,si⟩,⟨ej,sj⟩,⟨ek,sk⟩,?_,?_,?_⟩
  · rintro rfl
    rw [slot_rest ei ai] at aj
    contradiction
  · rintro rfl
    exact third_flash ei ai ⟨j,ej,(now_iff _ _ _ ej).mp aj⟩ ak
  · rintro rfl
    rw [slot_rest ej aj] at ak
    contradiction

-- Each undirected edge of the integer lattice has exactly one name,
-- its lower endpoint and positive coordinate direction.
abbrev Point (d : ℕ) := Fin d → ℤ
variable {d : ℕ}
def up (x : Point d) (i : Fin d) : Point d :=
  fun j => x j + if j = i then 1 else 0
def grid (u : Point d) (e : Point d × Fin d) :=
  u = e.1 ∨ u = up e.1 e.2
def height (x : Point d) := ∑ i, x i

theorem uphill (x : Point d) (i : Fin d) : height x < height (up x i) := by
  refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i,Finset.mem_univ _,?_⟩
  · simp [up]
    split <;> simp
  · simp [up]

theorem dimension (s : Finset (Point d)) (ne : s.Nonempty) (z : Pair (@grid d))
    (flash3 : ∀ u ∈ s, witness grid (· ∈ s) u z ∧
      witness grid (· ∈ s) u (twice grid z) ∧
      witness grid (· ∈ s) u (twice grid (twice grid z))) :
    3 ≤ d := by
  obtain ⟨u,hu,lo⟩ := s.exists_min_image height ne
  obtain ⟨a,b,c⟩ := flash3 u hu
  obtain ⟨i,j,k,xi,xj,xk,ij,ik,jk⟩ := three_slots a b c
  have base (e : Point d × Fin d) (h : grid u e ∧ inside grid (· ∈ s) e) : u = e.1 := by
    rcases h.1 with l|l
    · exact l
    · have y := lo e.1 (h.2 e.1 (Or.inl rfl))
      rw [l] at y
      exact (not_lt_of_ge y (uphill _ _)).elim
  have sep (x y : Point d × Fin d) (a : u = x.1) (b : u = y.1)
      (h : x ≠ y) : x.2 ≠ y.2 := fun l => h (Prod.ext (a.symm.trans b) l)
  have p := sep i j (base i xi) (base j xj) ij
  have q := sep i k (base i xi) (base k xk) ik
  have r := sep j k (base j xj) (base k xk) jk
  have sz := Finset.card_le_univ ({i.2,j.2,k.2} : Finset (Fin d))
  simpa [p,q,r] using sz

-- A protected pair. Every neighbour of u other than v belongs to the
-- left wall, and dually for v. No other ambient incidence is specified.
structure Frame (inc : V → E → Prop) where
  u : V
  v : V
  L : V → Prop
  R : V → Prop
  left : E → Prop
  mid : E → Prop
  right : E → Prop
  reach : (∃ i, left i) ∧ (∃ i, mid i) ∧ (∃ i, right i)
  atU : ∀ i, inc u i ↔ left i ∨ mid i
  atV : ∀ i, inc v i ↔ right i ∨ mid i
  toL : ∀ i, left i → ∃ w, L w ∧ ∀ t, inc t i ↔ t = u ∨ t = w
  link : ∀ i, mid i → ∀ t, inc t i ↔ t = u ∨ t = v
  toR : ∀ i, right i → ∃ w, R w ∧ ∀ t, inc t i ↔ t = v ∨ t = w

def uniformTag (z : Pair inc) (set : E → Prop) (a : Tag) :=
  ∀ i, set i → symbol inc i z = a

def detects (a b : Tag) : Bool := decide (a = now ∨ b = now)

theorem sensor (z : Pair inc) (u : V) (x y : E → Prop)
    (atU : ∀ i, inc u i ↔ x i ∨ y i) (nx : ∃ i, x i) (ny : ∃ i, y i)
    {a b : Tag} (sx : uniformTag z x a) (sy : uniformTag z y b) :
    lamp inc u z = detects a b := by
  unfold lamp detects
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨i,hi,bi⟩
    have k := (now_iff z i u hi).mpr bi
    rcases (atU i).mp hi with ix|iy
    · exact .inl ((sx i ix).symm.trans k)
    · exact .inr ((sy i iy).symm.trans k)
  · rintro (ha|hb)
    · obtain ⟨i,h⟩ := nx
      have e := (atU i).mpr (.inl h)
      exact ⟨i,e,(now_iff z i u e).mp ((sx i h).trans ha)⟩
    · obtain ⟨i,h⟩ := ny
      have e := (atU i).mpr (.inr h)
      exact ⟨i,e,(now_iff z i u e).mp ((sy i h).trans hb)⟩

theorem leg {s : V → Prop} {p : Bool} {z : Pair inc} (h : Wall inc s p z)
    {u : V} {x : E → Prop} (e : ∀ i, x i → ∃ w, s w ∧ ∀ t, inc t i ↔ t = u ∨ t = w)
    {a : Tag} (hx : uniformTag z x a) :
    uniformTag (dynamics inc z) x (update a (lamp inc u z || p)) := by
  intro i hi
  obtain ⟨w,hw,ends⟩ := e i hi
  have k : lamp inc w z = p := by simp [lamp,lit h hw]
  rw [(edge inc u w i ends).evolve,hx i hi,k]

abbrev Phase := Fin 6
def onLeft (t : Phase) : Bool := decide (t = 0 ∨ t = 2 ∨ t = 4)
def ltag (t : Phase) : Tag := ![now,old,same,diff,diff,same] t
def mtag (t : Phase) : Tag := ![diff,same,diff,diff,diff,diff] t
def rtag (t : Phase) : Tag := ![same,now,old,same,diff,diff] t
def signals (t : Phase) : Flags :=
  (detects (ltag t) (mtag t), detects (rtag t) (mtag t))

theorem cycle_table (t : Phase) :
    (!onLeft t) = onLeft (t+1) ∧
    update (ltag t) ((signals t).1 || onLeft t) = ltag (t+1) ∧
    update (mtag t) ((signals t).1 || (signals t).2) = mtag (t+1) ∧
    update (rtag t) ((signals t).2 || !onLeft t) = rtag (t+1) ∧
    tick (signals t) (signals (t+1)) = if t = 0 then 1 else 0 := by
  decide +revert

variable (g : Frame inc)
structure Ready (t : Phase) (z : Pair inc) : Prop where
  l : Wall inc g.L (onLeft t) z
  r : Wall inc g.R (!onLeft t) z
  a : uniformTag z g.left (ltag t)
  b : uniformTag z g.mid (mtag t)
  c : uniformTag z g.right (rtag t)

def read (z : Pair inc) : Flags := (lamp inc g.u z,lamp inc g.v z)

theorem display {t : Phase} {z : Pair inc} (h : Ready g t z) : read g z = signals t :=
  Prod.ext (sensor z _ _ _ g.atU g.reach.1 g.reach.2.1 h.a h.b)
    (sensor z _ _ _ g.atV g.reach.2.2 g.reach.2.1 h.c h.b)

theorem protected_step {t : Phase} {z : Pair inc} (h : Ready g t z) :
    Ready g (t+1) (dynamics inc z) := by
  obtain ⟨p,a,b,c,_⟩ := cycle_table t
  have u : lamp inc g.u z = (signals t).1 := congrArg Prod.fst (display g h)
  have v : lamp inc g.v z = (signals t).2 := congrArg Prod.snd (display g h)
  constructor
  · rw [← p]; exact retain h.l
  · rw [← p]; exact retain h.r
  · rw [← a,← u]; exact leg h.l g.toL h.a
  · intro i hi
    rw [(edge inc g.u g.v i (g.link i hi)).evolve,h.b i hi,u,v,b]
  · rw [← c,← v]; exact leg h.r g.toR h.c

-- Both flags come from the exchange itself. The program update does
-- not consult the phase index, the walls or any external schedule.
variable {W : Type} (P : Equiv.Perm W)
def motor := coupled P (dynamics inc)
  (fun z => (read g z, read g (dynamics inc z)))

theorem move {t : Phase} {z : Pair inc} (h : Ready g t z) (w : W) :
    motor g P (z,w) = (dynamics inc z,if t = 0 then P w else w) := by
  change (dynamics inc z,drive P (read g z) (read g (dynamics inc z)) w) = _
  rw [display g h,display g (protected_step g h)]
  unfold drive
  rw [(cycle_table t).2.2.2.2]
  by_cases a : t = 0 <;> simp [a]

theorem six {t : Phase} {z : Pair inc} (h : Ready g t z) (w : W) :
    ∃ z', Ready g t z' ∧ ((motor g P)^[6]) (z,w) = (z',P w) := by
  have a := protected_step g h
  have b := protected_step g a
  have c := protected_step g b
  have d := protected_step g c
  have e := protected_step g d
  have f := protected_step g e
  have loop : ∀ q : Phase, q + 1 + 1 + 1 + 1 + 1 + 1 = q := by decide
  rw [loop t] at f
  refine ⟨_,f,?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply,
    move g P h,move g P a,move g P b,move g P c,move g P d,move g P e]
  fin_cases t <;> rfl

theorem compute {t : Phase} {z : Pair inc} (h : Ready g t z) (w : W) (n : ℕ) :
    ∃ z', Ready g t z' ∧ ((motor g P)^[6*n]) (z,w) = (z',P^[n] w) := by
  induction n with
  | zero => exact ⟨z,h,by simp⟩
  | succ n ih =>
    obtain ⟨y,hy,k⟩ := ih
    obtain ⟨u,hu,m⟩ := six g P hy (P^[n] w)
    refine ⟨u,hu,?_⟩
    rw [Nat.mul_succ,add_comm,Function.iterate_add_apply,k,m,Function.iterate_succ_apply']

theorem store {t : Phase} {z : Pair inc} (h : Ready g t z) (x : Tape) (n : ℕ) :
    (((motor g writer)^[6*n]) (z,0,x)).2 = ((n : ℤ),segment x n) := by
  obtain ⟨_,_,e⟩ := compute g writer h (0,x) n
  rw [e]
  exact archive x n

-- The lower bound is sharp. In the full cubic lattice the eight
-- vertices of the unit cube can support the oscillation on their own.
def corner (b : Fin 3 → Bool) : Point 3 := fun i => if b i then 1 else 0
def cube : Finset (Point 3) := Finset.univ.image corner

theorem cube_leg {u : Point 3} (hu : u ∈ cube) (j : Fin 3) :
    ∃ e, grid u e ∧ inside grid (· ∈ cube) e ∧ e.2 = j := by
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hu
  let low := Function.update b j false
  let high := Function.update b j true
  have eq : up (corner low) j = corner high := by
    funext i
    by_cases h : i = j <;> simp [up,corner,low,high,h]
  refine ⟨(corner low,j),?_,?_,rfl⟩
  · change corner b = corner low ∨ corner b = up (corner low) j
    rw [eq]
    cases h : b j with
    | false => left; simp [low,← h]
    | true => right; simp [high,← h]
  · intro x hx
    change x = corner low ∨ x = up (corner low) j at hx
    rw [eq] at hx
    rcases hx with rfl|rfl
    · exact Finset.mem_image.mpr ⟨low,Finset.mem_univ _,rfl⟩
    · exact Finset.mem_image.mpr ⟨high,Finset.mem_univ _,rfl⟩

def cubeSeed : Pair (@grid 3) :=
  ⟨(fun _ => some false, fun e =>
      if inside grid (· ∈ cube) e then ![none,some false,some true] e.2 else some true),
    by rintro u ⟨i,_,h⟩; contradiction⟩

theorem cube_wall : cube.Nonempty ∧ Wall grid (· ∈ cube) true cubeSeed := by
  refine ⟨⟨_,Finset.mem_image.mpr ⟨fun _ => false,Finset.mem_univ _,rfl⟩⟩,?_⟩
  intro u hu a ha
  have assign : ∃ j : Fin 3, encode (some false) (![none,some false,some true] j) = a := by
    cases a with
    | old => exact (ha rfl).elim
    | now => exact ⟨0,rfl⟩
    | same => exact ⟨1,rfl⟩
    | diff => exact ⟨2,rfl⟩
  obtain ⟨j,hj⟩ := assign
  obtain ⟨e,he,k,r⟩ := cube_leg hu j
  refine ⟨e,he,k,?_⟩
  simpa only [symbol,cubeSeed,ite_eq_left k,r] using hj

-- This particular local pattern can neither be destroyed nor freshly
-- assembled by the autonomous dynamics, even with an infinite exterior.
def reflect : Tag → Tag
  | old => now
  | now => old
  | same => same
  | diff => diff

theorem mirror_symbol {u : V} {i : E} (hi : inc u i) (z : Pair inc) :
    symbol inc i (flipPair inc z) = reflect (symbol inc i z) := by
  change encode (z.val.2 i) (z.val.1 i) = reflect (encode (z.val.1 i) (z.val.2 i))
  cases a : z.val.1 i <;> cases b : z.val.2 i
  · exact (z.property u ⟨i,hi,a⟩ ⟨i,hi,b⟩).elim
  all_goals simp [encode,reflect,eq_comm]
  split <;> simp_all

theorem mirror_wall {s : V → Prop} {p : Bool} {z : Pair inc}
    (h : Wall inc s p z) : Wall inc s (!p) (flipPair inc z) := by
  intro u hu a ha
  have hb : allowed p (reflect a) := by
    cases a <;> cases p <;> simp_all [allowed,reflect]
  obtain ⟨i,e,m,k⟩ := h u hu (reflect a) hb
  refine ⟨i,e,m,?_⟩
  rw [mirror_symbol e,k]
  cases a <;> rfl

def opposite : Frame inc where
  u := g.v
  v := g.u
  L := g.R
  R := g.L
  left := g.right
  mid := g.mid
  right := g.left
  reach := ⟨g.reach.2.2,g.reach.2.1,g.reach.1⟩
  atU := g.atV
  atV := g.atU
  toL := g.toR
  link := fun i h v => (g.link i h v).trans or_comm
  toR := g.toL

theorem mirror_phase (t : Phase) :
    onLeft (2-t) = onLeft t ∧ reflect (rtag t) = ltag (2-t) ∧
      reflect (mtag t) = mtag (2-t) ∧ reflect (ltag t) = rtag (2-t) ∧
      2 - (2 - (t+1) + 1) = t := by decide +revert

theorem mirror {t : Phase} {z : Pair inc} (h : Ready g t z) :
    Ready (opposite g) (2-t) (flipPair inc z) := by
  obtain ⟨p,l,m,r,_⟩ := mirror_phase t
  constructor
  · rw [p]
    simpa only [opposite,Bool.not_not] using mirror_wall h.r
  · rw [p]
    exact mirror_wall h.l
  · intro i hi
    rw [mirror_symbol ((g.atV i).mpr (.inl hi)),h.c i hi,l]
  · intro i hi
    rw [mirror_symbol ((g.atU i).mpr (.inr hi)),h.b i hi,m]
  · intro i hi
    rw [mirror_symbol ((g.atU i).mpr (.inl hi)),h.a i hi,r]

theorem no_birth (t : Phase) (z : Pair inc) :
    Ready g (t+1) (dynamics inc z) ↔ Ready g t z := by
  refine ⟨fun h => ?_,protected_step g⟩
  have a := mirror (opposite g) (protected_step (opposite g) (mirror g h))
  rw [(mirror_phase t).2.2.2.2] at a
  change Ready g t (flipPair inc (step inc (flipPair inc (step inc z)))) at a
  rw [reverse_step] at a
  exact a

-- A sharp bound for this interface independent of the middle and right
-- tags. A positive tick requires a flash on the common left contacts.
def credit (p : Bool) (a : Tag) : ℤ :=
  match a with
  | old => 0
  | now => 5
  | same => if p then 1 else 4
  | diff => if p then 3 else 2

theorem credit_bounds (p : Bool) (a : Tag) : 0 ≤ credit p a ∧ credit p a ≤ 5 := by
  cases a <;> cases p <;> decide

theorem charge (a : Tag) (p q : Bool) (h : ok a q p) :
    6 * (if a = now then (1 : ℤ) else 0) + credit (!p) (update a (q || p)) ≤
      1 + credit p a := by
  cases a <;> decide +revert

theorem source {z : Pair inc} {a : Tag} (ha : uniformTag z g.left a) :
    tick (read g z) (read g (dynamics inc z)) ≤ if a = now then 1 else 0 := by
  have cond : lamp inc g.u z = true → lamp inc g.v z = false → a = now := by
    intro hu hv
    obtain ⟨i,e,k⟩ := of_decide_eq_true hu
    rcases (g.atU i).mp e with l|m
    · exact (ha i l).symm.trans ((now_iff z i g.u e).mpr k)
    · have t : lamp inc g.v z = true := decide_eq_true ⟨i,(g.atV i).mpr (.inr m),k⟩
      rw [hv] at t
      contradiction
  have t := gap inc g.v z
  unfold read tick val
  by_cases w : a = now
  · simp [w]
    split_ifs <;> omega
  · cases u : lamp inc g.u z <;> cases v : lamp inc g.v z <;>
      simp [u,v,w] at cond t ⊢ <;> simp_all <;> split_ifs <;> omega

def net (z : Pair inc) (n : ℕ) : ℤ :=
  ∑ j ∈ Finset.range n, tick (read g ((dynamics inc)^[j] z))
    (read g (dynamics inc ((dynamics inc)^[j] z)))

theorem budget (n : ℕ) {z : Pair inc} {a : Tag} {p : Bool}
    (h : Wall inc g.L p z) (ha : uniformTag z g.left a) :
    6 * net g z n ≤ n + credit p a := by
  induction n generalizing z a p with
  | zero => simpa [net] using (credit_bounds p a).1
  | succ n ih =>
    have later := ih (retain h) (leg h g.toL ha)
    obtain ⟨i,hi⟩ := g.reach.1
    obtain ⟨w,hw,e⟩ := g.toL i hi
    have yes := (edge inc g.u w i e).valid z
    have sign : lamp inc w z = p := by simp [lamp,lit h hw]
    rw [ha i hi,sign] at yes
    have cost := charge a p _ yes
    have le := source g ha
    unfold net at later ⊢
    rw [Finset.sum_range_succ']
    simp only [Function.iterate_succ_apply,Function.iterate_zero_apply,Nat.cast_succ]
    linarith

theorem speed_limit (n : ℕ) {z : Pair inc} {a : Tag} {p : Bool}
    (h : Wall inc g.L p z) (ha : uniformTag z g.left a) :
    6 * net g z n ≤ n + 5 :=
  (budget g n h ha).trans (by gcongr; exact (credit_bounds p a).2)

end
end DeepThought.PulseWall
