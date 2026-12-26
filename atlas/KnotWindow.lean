import atlas.KnotRegister

namespace DeepThought.KnotWindow
open Function Finset RecordKnot RecordKnot.Site KnotRegister

structure Reader (M : Type*) where
  blank : M
  out : M → Bool
  edge : Bool → Bool → Equiv.Perm M

variable {M : Type*} (R : Reader M)
abbrev Stream := ℕ → Bool

-- Output sees only the register. Each transition uses the full ordered pair.
abbrev move (m : M) (u : Stream) := run Prod.mk (fun p => R.edge p.1 p.2) m u

def gap (H : ℕ) (a : Bool) (m : M) (u : Stream) :=
  ∀ t k : ℕ, t < k → k < t + H →
    R.out (move R m u t) = a ∨ R.out (move R m u k) = a

-- Permit an arbitrary fixed finite warm-up before imposing the bound.
def valid (H : ℕ) :=
  ∃ N : ℕ, ∀ x : Field, ∀ t k : ℕ, N ≤ t → t < k → k < t + H →
    R.out (move R R.blank (signal x) t) = x root ∨
    R.out (move R R.blank (signal x) k) = x root

theorem advance (m : M) (u : Stream) (n : ℕ) :
    move R m u (n+1) = R.edge (u n) (u (n+1)) (move R m u n) := by
  rw [move,run]

theorem inject (u : Stream) (n : ℕ) : Injective (fun m => move R m u n) := by
  induction n with
  | zero => exact fun _ _ h => h
  | succ n ih =>
    intro a b e
    simp only [advance] at e
    exact ih ((R.edge _ _).injective e)

def joinAt (u : Stream) (p : ℕ) (v : Stream) : Stream :=
  fun k => if k ≤ p then u k else v (k-p)

theorem past (u v : Stream) (p t : ℕ) (h : t ≤ p) (m : M) :
    move R m (joinAt u p v) t = move R m u t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [advance,advance,ih (by omega)]
    simp only [joinAt,ite_eq_left h,ite_eq_left (show t ≤ p by omega)]

theorem joined (u v : Stream) (p : ℕ) (e : u p = v 0) (k : ℕ) :
    joinAt u p v (p+k) = v k := by
  cases k with
  | zero => simp [joinAt,e]
  | succ k => simp [joinAt]

theorem future (u v : Stream) (p : ℕ) (e : u p = v 0) (k : ℕ) (m : M) :
    move R m (joinAt u p v) (p+k) = move R (move R m u p) v k := by
  induction k with
  | zero => exact past R u v p p le_rfl m
  | succ k ih =>
    rw [← Nat.add_assoc,advance,ih,advance,joined u v p e k,Nat.add_assoc,joined u v p e]

theorem loop (a : Bool) (m : M) (t : ℕ) :
    move R m (fun _ => a) t = ((R.edge a a)^[t]) m := by
  induction t with
  | zero => rfl
  | succ t ih => rw [advance,ih,iterate_succ_apply']

-- A constant prefix can bring the blank back after any warm-up.
theorem from_start [Fintype M] {H : ℕ} (ok : valid R H) (v : Stream) :
    gap R H (v 0) R.blank v := by
  obtain ⟨N,h⟩ := ok
  let u : Stream := fun _ => v 0
  let g := R.edge (v 0) (v 0)
  let p := orderOf g * N
  have le : N ≤ p := Nat.le_mul_of_pos_left _ (orderOf_pos g)
  have ret : move R R.blank u p = R.blank := by
    unfold u
    rw [loop]
    change g^[orderOf g * N] R.blank = _
    rw [Equiv.Perm.iterate_eq_pow,pow_mul,pow_orderOf_eq_one,one_pow]
    rfl
  intro t k lt near
  let w := joinAt u p v
  have start : initialise w root = v 0 := by
    change signal (initialise w) 0 = _
    rw [realise_stream]
    simp [w,joinAt,u]
  have a := h (initialise w) (p+t) (p+k) (by omega) (by omega) (by omega)
  rw [start,realise_stream] at a
  unfold w at a
  rw [future R u v p rfl, future R u v p rfl,ret] at a
  exact a

-- States reached with initial value a and current port i.
def reach (a i : Bool) (m : M) :=
  ∃ (u : Stream) (t : ℕ), u 0 = a ∧ u t = i ∧ move R R.blank u t = m

theorem initial (a : Bool) : reach R a a R.blank :=
  ⟨fun _ => a,0,rfl,rfl,rfl⟩

theorem follow {a : Bool} {m : M} (u : Stream) (h : reach R a (u 0) m) (t : ℕ) :
    reach R a (u t) (move R m u t) := by
  obtain ⟨v,p,b,e,rfl⟩ := h
  exact ⟨joinAt v p u,p+t,by simp [joinAt,b],joined v u p e t,future R v u p e t _⟩

theorem hop {a i : Bool} {m : M} (j : Bool) (h : reach R a i m) :
    reach R a j (R.edge i j m) := by
  let v : Stream := fun n => if n = 0 then i else j
  have p := follow R (a:=a) (m:=m) v h 1
  rw [advance] at p
  exact p

theorem continues [Fintype M] {H : ℕ} (ok : valid R H) {a : Bool} {m : M}
    (v : Stream) (mem : reach R a (v 0) m) : gap R H a m v := by
  obtain ⟨u,p,b,e,rfl⟩ := mem
  intro t k lt near
  have h := from_start R ok (joinAt u p v) (p+t) (p+k) (by omega) (by omega)
  rw [future R u v p e,future R u v p e] at h
  simpa only [joinAt,ite_eq_left (Nat.zero_le p),b] using h

theorem separate [Fintype M] {H : ℕ} (big : 3 ≤ H) (ok : valid R H)
    {a b i : Bool} {m : M} (p : reach R a i m) (q : reach R b i m) : a = b := by
  let v : Stream := fun _ => i
  have h := continues R ok (a:=a) (m:=m) v p
  have g := continues R ok (a:=b) (m:=m) v q
  have p01 := h 0 1 (by decide) (by omega)
  have p12 := h 1 2 (by decide) (by omega)
  have p02 := h 0 2 (by decide) (by omega)
  have q01 := g 0 1 (by decide) (by omega)
  have q12 := g 1 2 (by decide) (by omega)
  have q02 := g 0 2 (by decide) (by omega)
  grind

abbrev fav := R.out R.blank
abbrev other := !(fav R)
theorem differ : fav R ≠ other R := by unfold other; cases fav R <;> decide

-- H successive points on the self-loop driven by the initially
-- misread bit are distinct. All are possible at either port.
def orbit {H : ℕ} (t : Fin H) : M := ((R.edge (other R) (other R))^[t.val]) R.blank

theorem on_orbit {H : ℕ} (t : Fin H) : reach R (other R) (other R) (orbit R t) :=
  ⟨fun _ => other R,t.val,rfl,rfl,loop R _ _ _⟩

variable [Fintype M] {H : ℕ}

theorem orbit_inj (ok : valid R H) : Injective (orbit R (H:=H)) := by
  let a := other R
  let g := R.edge a a
  have bad : R.out R.blank ≠ a := differ R
  have diff {s t : Fin H} (lt : s < t) (eq : orbit R s = orbit R t) : False := by
    have back : g^[t.val-s.val] R.blank = R.blank := by
      apply g.injective.iterate s.val
      rw [← iterate_add_apply,Nat.add_sub_of_le lt.le]
      exact eq.symm
    have u := from_start R ok (fun _ => a) 0 (t.val-s.val) (by omega) (by omega)
    rw [loop,loop] at u
    change R.out R.blank = a ∨ R.out (g^[t.val-s.val] R.blank) = a at u
    rw [back] at u
    exact bad (u.elim id id)
  intro s t eq
  exact le_antisymm (not_lt.mp (fun l => diff l eq.symm)) (not_lt.mp (fun l => diff l eq))

def anchor (i : Bool) := R.edge (fav R) i R.blank

omit [Fintype M] in
theorem anchored (i : Bool) : reach R (fav R) i (anchor R i) :=
  hop R i (initial R _)

-- H possible states for one target and one for the other.
def pack (i : Bool) : Option (Fin H) → M
  | none => anchor R i
  | some s => R.edge (other R) i (orbit R s)

theorem pack_inj (big : 3 ≤ H) (ok : valid R H) (i : Bool) :
    Injective (pack R (H:=H) i) := by
  have dis (s : Fin H) : anchor R i ≠ R.edge (other R) i (orbit R s) := by
    intro e
    have h := anchored R i
    rw [e] at h
    exact differ R (separate R big ok h (hop R i (on_orbit R s)))
  rintro (_|s) (_|t) e
  · rfl
  · exact (dis t e).elim
  · exact (dis s e.symm).elim
  · exact congrArg some (orbit_inj R ok ((R.edge _ _).injective e))

theorem minimum (big : 3 ≤ H) (ok : valid R H) :
    H + 1 ≤ Fintype.card M := by
  simpa using Fintype.card_le_of_injective _ (pack_inj R big ok true)

theorem only_anchor (big : 3 ≤ H) (ok : valid R H) (cap : Fintype.card M = H+1)
    {i : Bool} {m : M} (h : reach R (fav R) i m) : m = anchor R i := by
  have sur := ((Fintype.bijective_iff_injective_and_card (pack R (H:=H) i)).mpr
    ⟨pack_inj R big ok i,by simp [cap]⟩).2
  obtain ⟨(_|s),rfl⟩ := sur m
  · rfl
  · exact (differ R (separate R big ok h (hop R i (on_orbit R s)))).elim

theorem fav_right (big : 3 ≤ H) (ok : valid R H) (cap : Fintype.card M = H+1)
    {i : Bool} {m : M} (h : reach R (fav R) i m) : R.out m = fav R := by
  have fixed : R.edge i i m = m :=
    (only_anchor R big ok cap (hop R i h)).trans (only_anchor R big ok cap h).symm
  have a := continues R ok (a:=fav R) (m:=m) (fun _ => i) h 0 1 (by decide) (by omega)
  change R.out m = fav R ∨ R.out (R.edge i i m) = fav R at a
  rw [fixed] at a
  exact a.elim id id

-- The two distinct anchors both output the favoured bit. At every
-- port at least one therefore belongs to the other target's states.
theorem two_slots (big : 3 ≤ H) (ok : valid R H) (cap : Fintype.card M = H+1) :
    R.blank ≠ anchor R (other R) ∧ R.out (anchor R (other R)) = fav R := by
  refine ⟨?_,fav_right R big ok cap (anchored R _)⟩
  intro e
  have h := initial R (other R)
  rw [e] at h
  exact differ R (separate R big ok (anchored R _) h)

-- Send an ensemble of H alternatives down the same future path.
-- Together with the current favoured anchor they still fill all slots.
theorem misses_somewhere (big : 3 ≤ H) (ok : valid R H) (cap : Fintype.card M = H+1)
    (u : Stream) (start : u 0 = other R) (k : ℕ) :
    ∃ s : Fin H, R.out (move R (orbit R s) u k) ≠ other R := by
  let g := fun s : Fin H => move R (orbit R s) u k
  have gi : Injective g := (inject R u k).comp (orbit_inj R ok)
  have avoid (s : Fin H) : anchor R (u k) ≠ g s := by
    intro e
    have h := anchored R (u k)
    rw [e] at h
    exact differ R (separate R big ok h (follow R u (by rw [start]; exact on_orbit R s) k))
  let cover : Option (Fin H) → M := fun s => s.elim (anchor R (u k)) g
  have uniq : Injective cover := by
    rintro (_|s) (_|t) h
    · rfl
    · exact (avoid t h).elim
    · exact (avoid s h.symm).elim
    · exact congrArg some (gi h)
  have sur := ((Fintype.bijective_iff_injective_and_card cover).mpr ⟨uniq,by simp [cap]⟩).2
  obtain ⟨ne,v⟩ := two_slots R big ok cap
  by_contra! none
  have collapse (m : M) (d : R.out m = fav R) : m = anchor R (u k) := by
    obtain ⟨(_|s),rfl⟩ := sur m
    · rfl
    · exact (differ R (d.symm.trans (none s))).elim
  exact ne ((collapse R.blank rfl).trans (collapse _ v).symm)

theorem every_window (big : 3 ≤ H) (ok : valid R H) (cap : Fintype.card M = H+1)
    (u : Stream) (start : u 0 = other R) (k : ℕ) :
    ∃ t, k ≤ t ∧ t < k+H ∧ R.out (move R R.blank u t) ≠ other R := by
  choose slot miss using fun i : Fin H => misses_somewhere R big ok cap u start (k+i.val)
  have diff {i j : Fin H} (l : i < j) (e : slot i = slot j) : False := by
    have a := continues R ok (a:=other R) (m:=orbit R (slot j)) u
      (by rw [start]; exact on_orbit R _) (k+i.val) (k+j.val) (by omega) (by omega)
    have b := miss i
    rw [e] at b
    exact a.elim b (miss j)
  have inj : Injective slot := by
    intro i j e
    exact le_antisymm (not_lt.mp (fun l => diff l e.symm)) (not_lt.mp (fun l => diff l e))
  obtain ⟨i,eq⟩ := Finite.surjective_of_injective inj ⟨0,by omega⟩
  have h := miss i
  rw [eq] at h
  exact ⟨k+i.val,by omega,by omega,h⟩

-- Errors are a clock even on a non-repeating input. The branch whose
-- label matches the blank is correct on every frame.
theorem cadence (big : 3 ≤ H) (ok : valid R H) (cap : Fintype.card M = H+1)
    (u : Stream) (start : u 0 = other R) (t : ℕ) :
    R.out (move R R.blank u t) ≠ other R ↔ H ∣ t := by
  have spaced := from_start R ok u
  rw [start] at spaced
  have all_mul (n : ℕ) : R.out (move R R.blank u (H*n)) ≠ other R := by
    induction n with
    | zero => rw [Nat.mul_zero]; exact differ R
    | succ n ih =>
      obtain ⟨k,lo,hi,miss⟩ := every_window R big ok cap u start (H*n+1)
      rw [Nat.mul_succ]
      by_cases e : k = H*n+H
      · rwa [← e]
      · exact ((spaced (H*n) k (by omega) (by omega)).elim ih miss).elim
  constructor
  · intro miss
    have h := Nat.mod_add_div t H
    have b := Nat.mod_lt t (show 0 < H by omega)
    by_cases eq : H*(t/H) = t
    · exact ⟨_,eq.symm⟩
    · exact ((spaced (H*(t/H)) t (by omega) (by omega)).elim (all_mul _) miss).elim
  · rintro ⟨n,rfl⟩
    exact all_mul n

theorem preferred (big : 3 ≤ H) (ok : valid R H) (cap : Fintype.card M = H+1)
    (u : Stream) (start : u 0 = fav R) (t : ℕ) :
    R.out (move R R.blank u t) = fav R :=
  fav_right R big ok cap (follow R u (by rw [start]; exact initial R _) t)

-- The entire transition table, not just the displayed time series,
-- is forced up to a separate change of coordinates at each port.
def arrive (a i : Bool) (t : ℕ) (m : M) :=
  ∃ u : Stream, u 0 = a ∧ u t = i ∧ move R R.blank u t = m

omit [Fintype M] in
theorem arrivals {a i : Bool} {t : ℕ} {m : M} (h : arrive R a i t m) :
    reach R a i m := by
  obtain ⟨u,b,c,d⟩ := h
  exact ⟨u,t,b,c,d⟩

omit [Fintype M] in
theorem next_port {a i : Bool} {t : ℕ} {m : M} (h : arrive R a i t m) (j : Bool) :
    arrive R a j (t+1) (R.edge i j m) := by
  obtain ⟨u,b,e,rfl⟩ := h
  let v : Stream := fun k => if k = 0 then i else j
  refine ⟨joinAt u t v,by simp [joinAt,b],joined u v t e 1,?_⟩
  rw [future R u v t e 1,advance]
  rfl

omit [Fintype M] in
theorem phased (i : Bool) (s : Fin H) :
    arrive R (other R) i (s.val+1) (pack R i (some s)) :=
  next_port R (t:=s.val) (m:=orbit R s) (i:=other R)
    ⟨fun _ => other R,rfl,rfl,loop R _ _ _⟩ i

theorem pack_bij (big : 3 ≤ H) (ok : valid R H) (cap : Fintype.card M = H+1) (i : Bool) :
    Bijective (pack R (H:=H) i) :=
  (Fintype.bijective_iff_injective_and_card _).mpr ⟨pack_inj R big ok i,by simp [cap]⟩

theorem future_probe (big : 3 ≤ H) (ok : valid R H) (cap : Fintype.card M = H+1)
    {i : Bool} {n : ℕ} {m : M} (h : arrive R (other R) i n m) (d : ℕ) :
    R.out (move R m (fun _ => i) d) ≠ other R ↔ H ∣ n+d := by
  obtain ⟨u,b,e,rfl⟩ := h
  let v : Stream := fun _ => i
  have k := cadence R big ok cap (joinAt u n v) (by simp [joinAt,b]) (n+d)
  rw [future R u v n e d] at k
  exact k

-- A common continuation tests the phase, so even histories which
-- used unrelated signals must agree about the age modulo H.
theorem phase_index (big : 3 ≤ H) (ok : valid R H) (cap : Fintype.card M = H+1)
    {i : Bool} {n : ℕ} (s : Fin H) (pos : 0 < n) (h : arrive R (other R) i n (pack R i (some s))) :
    (n-1) % H = s.val := by
  let d := H-(s.val+1)
  have a : H ∣ s.val+1+d := by rw [show s.val+1+d = H by unfold d; omega]
  have b := (future_probe R big ok cap h d).mp
    ((future_probe R big ok cap (phased R i s) d).mpr a)
  calc
    (n-1) % H = (n+d+s.val) % H := by
      rw [show n+d+s.val = n-1+H by unfold d; omega,Nat.add_mod_right]
    _ = s.val := by
      rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd b,Nat.zero_add,Nat.mod_mod,Nat.mod_eq_of_lt s.isLt]

def turn (s : Option (Fin H)) : Option (Fin H) :=
  s.map (fun i : Fin H => ⟨(i.val+1)%H,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)

theorem normal_form (big : 3 ≤ H) (ok : valid R H) (cap : Fintype.card M = H+1)
    (i j : Bool) (s : Option (Fin H)) :
    R.edge i j (pack R i s) = pack R j (turn s) := by
  cases s with
  | none => exact only_anchor R big ok cap (hop R j (anchored R i))
  | some s =>
    have h := next_port R (phased R i s) j
    obtain ⟨(_|t),e⟩ := (pack_bij R big ok cap j).2 (R.edge i j (pack R i (some s)))
    · rw [← e] at h
      exact (differ R (separate R big ok (anchored R j) (arrivals R h))).elim
    · rw [← e] at h
      have idx := phase_index R big ok cap t (by omega : 0 < s.val+1+1) h
      have eq : turn (some s) = some t := congrArg some (Fin.ext idx)
      rw [eq,e]

theorem port_independent_display (big : 3 ≤ H) (ok : valid R H) (cap : Fintype.card M = H+1)
    (i : Bool) (s : Fin H) :
    R.out (pack R i (some s)) ≠ other R ↔ s.val+1 = H := by
  have a := future_probe R big ok cap (phased R i s) 0
  rw [Nat.add_zero] at a
  change R.out (pack R i (some s)) ≠ other R ↔ H ∣ s.val+1 at a
  rw [a]
  exact ⟨fun h => le_antisymm s.isLt (Nat.le_of_dvd (by omega) h),fun h => by rw [h]⟩

-- Attainment for every H by a fixed point and an H-cycle in two
-- different coordinate systems, selected by the current signal.
section Example

abbrev Cells (L : ℕ) := Option (ZMod L)

def mask (L : ℕ) (b : Bool) : Equiv.Perm (Cells L) :=
  if b then Equiv.swap none (some 0) else Equiv.refl _

theorem unmask (L : ℕ) (b : Bool) (s : Cells L) : mask L b (mask L b s) = s := by
  cases b <;> simp [mask]

def tick (L : ℕ) : Equiv.Perm (Cells L) := Equiv.optionCongr (Equiv.addRight 1)

def display {L : ℕ} (s : Cells L) : Bool :=
  decide (s ≠ none ∧ s ≠ some 0)

def exampleReader (L : ℕ) : Reader (Cells L) where
  blank := none
  out := display
  edge i j := ((mask L i).trans (tick L)).trans (mask L j)

theorem example_run (L : ℕ) (u : Stream) (t : ℕ) :
    move (exampleReader L) none u t =
      mask L (u t) (if u 0 then some (t : ZMod L) else none) := by
  induction t with
  | zero =>
    change none = _
    cases u 0 <;> simp [mask]
  | succ t ih =>
    rw [advance,ih]
    change mask L (u (t+1)) (tick L (mask L (u t) (mask L (u t) _))) = _
    rw [unmask]
    cases u 0 <;> simp [tick]

theorem mask_display (L : ℕ) (b : Bool) (s : Cells L) :
    display (mask L b s) = display s := by
  cases b
  · rfl
  · by_cases n : s = none
    · simp [n,display,mask]
    by_cases z : s = some 0
    · simp [z,display,mask]
    simp [mask,Equiv.swap_apply_def,n,z]

theorem example_error (L : ℕ) (u : Stream) (t : ℕ) :
    (exampleReader L).out (move (exampleReader L) (exampleReader L).blank u t) ≠ u 0 ↔
      u 0 = true ∧ L ∣ t := by
  change display (move (exampleReader L) none u t) ≠ u 0 ↔ _
  rw [example_run,mask_display]
  cases u 0 <;> simp [display,ZMod.natCast_eq_zero_iff]

theorem attainable (L : ℕ) : valid (exampleReader L) L := by
  refine ⟨0,?_⟩
  intro x t k _ lt near
  by_contra! bad
  have a := ((example_error L (signal x) t).mp bad.1).2
  have b := ((example_error L (signal x) k).mp bad.2).2
  have le := Nat.le_of_dvd (by omega : 0 < k-t) (Nat.dvd_sub b a)
  omega

theorem size (L : ℕ) [NeZero L] : Fintype.card (Cells L) = L+1 := by
  rw [Fintype.card_option,ZMod.card]

end Example

end DeepThought.KnotWindow
