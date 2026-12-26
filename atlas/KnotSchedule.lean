import atlas.KnotWindow

namespace DeepThought.KnotSchedule
open Function RecordKnot RecordKnot.Site KnotRegister KnotWindow

-- One extra state parks the circulating phase just before a return.
-- Outer none is idle, some none is waiting, some (some i) is in motion.
abbrev Register (H : ℕ) := Option (Cells H)
def frameAt (H : ℕ) (b : Bool) : Equiv.Perm (Register H) :=
  if b then Equiv.swap none (some (some 0)) else Equiv.refl _

def showBit {H : ℕ} (s : Register H) :=
  decide (s ≠ none ∧ s ≠ some (some 0))

def active (H : ℕ) (b : Bool) : Equiv.Perm (Register H) :=
  Equiv.optionCongr ((tick H).trans (mask H b))

def controller (H : ℕ) : Reader (Register H) where
  blank := none
  out := showBit
  edge i j := ((frameAt H i).trans (active H j)).trans (frameAt H j)

def phase (H : ℕ) (u : Stream) : ℕ → Cells H
  | 0 => some 0
  | t+1 => mask H (u (t+1)) (tick H (phase H u t))

theorem unframe (H : ℕ) (b : Bool) (s : Register H) :
    frameAt H b (frameAt H b s) = s := by cases b <;> simp [frameAt]

theorem visible (H : ℕ) (b : Bool) (s : Register H) :
    showBit (frameAt H b s) = showBit s := by
  cases b
  · rfl
  · by_cases n : s = none
    · simp [n,showBit,frameAt]
    by_cases z : s = some (some 0)
    · simp [z,showBit,frameAt]
    simp [frameAt,Equiv.swap_apply_def,n,z]

theorem state (H : ℕ) (u : Stream) (t : ℕ) :
    move (controller H) none u t =
      frameAt H (u t) (if u 0 then some (phase H u t) else none) := by
  induction t with
  | zero =>
    change none = _
    cases u 0 <;> simp [frameAt,phase]
  | succ t ih =>
    rw [advance,ih]
    change frameAt H (u (t+1)) (active H (u (t+1))
      (frameAt H (u t) (frameAt H (u t) _))) = _
    rw [unframe]
    cases u 0 <;> rfl

theorem departure (H : ℕ) (u : Stream) (t : ℕ) :
    (controller H).out (move (controller H) (controller H).blank u t) ≠ u 0 ↔
      u 0 = true ∧ phase H u t = some 0 := by
  change showBit (move (controller H) none u t) ≠ u 0 ↔ _
  rw [state,visible]
  cases u 0 <;> simp [showBit]

theorem ordinary (H : ℕ) (b : Bool) (n : ℕ) (h : 0 < n) (lt : n < H) :
    mask H b (some (n : ZMod H)) = some (n : ZMod H) := by
  have nz : (n : ZMod H) ≠ 0 := fun e =>
    (Nat.le_of_dvd h ((ZMod.natCast_eq_zero_iff _ _).mp e)).not_gt lt
  cases b <;> simp [mask,Equiv.swap_apply_def,nz]

theorem quiet_steps (H : ℕ) (u : Stream) (t : ℕ) (e : phase H u t = some 0)
    (d : ℕ) (lt : d < H) : phase H u (t+d) = some (d : ZMod H) := by
  induction d with
  | zero => simpa using e
  | succ d ih =>
    rw [← Nat.add_assoc,phase,ih (by omega)]
    simpa [tick] using ordinary H (u (t+d+1)) (d+1) (by omega) lt

theorem safe (H : ℕ) : valid (controller H) H := by
  refine ⟨0,?_⟩
  intro x t k _ lt near
  by_contra! bad
  have a := ((departure H (signal x) t).mp bad.1).2
  have b := ((departure H (signal x) k).mp bad.2).2
  have c := quiet_steps H _ _ a (k-t) (by omega)
  rw [Nat.add_sub_of_le lt.le,b] at c
  have p := (ZMod.natCast_eq_zero_iff _ H).mp (Option.some.inj c.symm)
  have z := Nat.le_of_dvd (by omega : 0 < k-t) p
  omega

theorem cells (H : ℕ) [NeZero H] : Fintype.card (Register H) = H+2 := by
  rw [Fintype.card_option,size]

-- A requested sequence of exceptions on the initially wrong branch.
def allowed (H : ℕ) (e : Stream) :=
  e 0 = true ∧ ∀ t k, t < k → e t = true → e k = true → t + H ≤ k

def age (e : Stream) : ℕ → ℕ
  | 0 => 0
  | n+1 => if e (n+1) then 0 else age e n + 1

theorem previous (e : Stream) (h : e 0 = true) (t : ℕ) :
    age e t ≤ t ∧ e (t-age e t) = true := by
  induction t with
  | zero => simp [age,h]
  | succ t ih =>
    rw [age]
    split
    · simp_all
    · simpa using ih

def code (H t : ℕ) : Cells H := if t < H then some (t : ZMod H) else none

theorem zero_code (H : ℕ) (h : 0 < H) (t : ℕ) :
    code H t = some 0 ↔ t = 0 := by
  by_cases z : t = 0
  · simp [code,z,h]
  by_cases k : t < H
  · have nz : (t : ZMod H) ≠ 0 := fun a =>
      (Nat.le_of_dvd (by omega : 0 < t) ((ZMod.natCast_eq_zero_iff _ _).mp a)).not_gt k
    simp [code,k,nz,z]
  · simp [code,k,z]

-- On a return edge the incoming bit chooses the order of phase zero
-- and the waiting state. Everywhere else both choices coincide.
theorem available (H : ℕ) (pos : 0 < H) (e : Stream) (h : allowed H e) (t : ℕ) :
    ∃ b, mask H b (tick H (code H (age e t))) = code H (age e (t+1)) := by
  have now (he : e (t+1) = true) : H ≤ age e t + 1 := by
    obtain ⟨le,prev⟩ := previous e h.1 t
    have a := h.2 _ _ (by omega : t - age e t < t+1) prev he
    omega
  by_cases early : age e t + 1 < H
  · refine ⟨false,?_⟩
    have no : e (t+1) ≠ true := fun p => (now p).not_gt early
    rw [age,ite_eq_right no]
    simp [code,early,show age e t < H by omega,mask,tick]
  by_cases edge : age e t + 1 = H
  · have wrap : tick H (code H (age e t)) = some 0 := by
      have cast : (age e t : ZMod H) + 1 = 0 := by
        rw [← Nat.cast_add_one,edge,ZMod.natCast_self]
      simp [code,show age e t < H by omega,tick,cast]
    rw [wrap,age]
    split
    · exact ⟨false,by simp [mask,code,pos]⟩
    · exact ⟨true,by simp [mask,code,early]⟩
  · have park : tick H (code H (age e t)) = none := by
      simp [code,show ¬age e t < H by omega,tick]
    rw [park,age]
    split
    · exact ⟨true,by simp [mask,code,pos]⟩
    · exact ⟨false,by simp [mask,code,early]⟩

theorem prescribe_times (H : ℕ) (pos : 0 < H) (e : Stream) (h : allowed H e) :
    ∃ u : Stream, u 0 = true ∧ ∀ t,
      ((controller H).out (move (controller H) none u t) ≠ u 0 ↔ e t = true) := by
  choose f hf using available H pos e h
  let u : Stream := fun n => match n with
    | 0 => true
    | k+1 => f k
  have init : u 0 = true := rfl
  have trace (t : ℕ) : phase H u t = code H (age e t) := by
    induction t with
    | zero => simp [age,code,phase,pos]
    | succ t ih =>
      rw [phase,ih]
      exact hf t
  refine ⟨u,init,?_⟩
  intro t
  change (controller H).out (move (controller H) (controller H).blank u t) ≠ u 0 ↔ _
  rw [departure,init,trace,zero_code H pos]
  cases t with
  | zero => simp [age,h.1]
  | succ t => simp [age]

-- The same fixed device works for all schedules. All choices can be
-- encoded in a single initial field, with no later external intervention.
theorem schedules (H : ℕ) (pos : 0 < H) (e : Stream) :
    allowed H e ↔ ∃ x : Field, x root = true ∧ ∀ t,
      ((controller H).out (move (controller H) none (signal x) t) ≠ x root ↔ e t = true) := by
  constructor
  · intro h
    obtain ⟨u,a,b⟩ := prescribe_times H pos e h
    have l : initialise u root = u 0 := by
      change signal (initialise u) 0 = u 0
      rw [realise_stream]
    exact ⟨initialise u,l.trans a,by rw [realise_stream,l]; exact b⟩
  · rintro ⟨x,a,b⟩
    let _inst : NeZero H := ⟨pos.ne'⟩
    refine ⟨(b 0).mp ?_,?_⟩
    · change false ≠ x root
      rw [a]; decide
    · intro t k lt left right
      by_contra! near
      have p := from_start _ (safe H) (signal x) t k lt near
      exact p.elim ((b t).mpr left) ((b k).mpr right)

-- A fixed clocked observer of the display can read an arbitrary
-- new stream, at one prescribed position per H steps. This statement
-- makes no optimality claim about rates under variable-length coding.
def carries {M : Type*} (R : Reader M) (H : ℕ) :=
  ∀ msg : Stream, ∃ x : Field, x root = other R ∧ ∀ n : ℕ,
    (R.out (move R R.blank (signal x) (H*(n+1))) ≠ x root ↔ msg n = true)

theorem cost {M : Type*} [Fintype M] (R : Reader M) (H : ℕ) (big : 3 ≤ H)
    (ok : valid R H) (extra : carries R H) : H+2 ≤ Fintype.card M := by
  have lb := minimum R big ok
  by_contra! small
  obtain ⟨x,a,h⟩ := extra (fun _ => false)
  have e := (cadence R big ok (by omega) (signal x) a (H*(0+1))).mpr (dvd_mul_right _ _)
  rw [← a] at e
  have impossible := (h 0).mp e
  contradiction

def grid (H : ℕ) (msg : Stream) (t : ℕ) :=
  if t = 0 then true else if H ∣ t then msg (t / H - 1) else false

theorem permitted_grid (H : ℕ) (msg : Stream) : allowed H (grid H msg) := by
  have mult (t : ℕ) (h : grid H msg t = true) : H ∣ t := by
    by_cases z : t = 0
    · simp [z]
    by_contra q
    simp [grid,z,q] at h
  refine ⟨by simp [grid],?_⟩
  intro t k lt a b
  have q := Nat.le_of_dvd (by omega : 0 < k-t) (Nat.dvd_sub (mult k b) (mult t a))
  omega

theorem additional_stream (H : ℕ) (pos : 0 < H) : carries (controller H) H := by
  intro msg
  obtain ⟨x,a,h⟩ := (schedules H pos _).mp (permitted_grid H msg)
  refine ⟨x,a,?_⟩
  intro n
  have nz : H*(n+1) ≠ 0 := Nat.ne_of_gt (by positivity)
  change (controller H).out (move (controller H) none (signal x) (H*(n+1))) ≠ x root ↔ _
  rw [h,grid,ite_eq_right nz,ite_eq_left (dvd_mul_right H (n+1)),Nat.mul_div_cancel_left _ pos]
  rfl

-- An observer arriving arbitrarily late needs just three consecutive
-- output readings to recover the original bit, without knowing the age.
def vote (a b c : Bool) := if a = b then a else c

theorem recover_three {M : Type*} [Fintype M] (R : Reader M) {H : ℕ} (big : 3 ≤ H)
    (ok : valid R H) (x : Field) (t : ℕ) :
    let d := fun k => R.out (move R R.blank (signal x) k)
    vote (d t) (d (t+1)) (d (t+2)) = x root := by
  have g := from_start R ok (signal x)
  have a := g t (t+1) (by omega) (by omega)
  have b := g (t+1) (t+2) (by omega) (by omega)
  have c := g t (t+2) (by omega) (by omega)
  change vote _ _ _ = signal x 0
  unfold vote
  split <;> grind

end DeepThought.KnotSchedule
