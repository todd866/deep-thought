import atlas.KnotSchedule

namespace DeepThought.KnotArrow
open Function Finset RecordKnot RecordKnot.Site KnotRecovery KnotRegister KnotWindow KnotSchedule

-- With the initial bit fixed to one, vary a single bit per positive
-- shell. Every background on the other sites is allowed.
abbrev Word (n : ℕ) := Fin n → Bool
variable {n : ℕ}

def feed (w : Word n) : Stream
  | 0 => true
  | k+1 => if h : k < n then w ⟨k,h⟩ else false

def patternOf (u : Stream) (n : ℕ) : Word n := fun i => u (i.val+1)

theorem feed_at (w : Word n) (i : Fin n) : feed w (i.val+1) = w i := by
  simp [feed,i.isLt]

noncomputable def toggleShells (y : Field) (w : Word n) : Field :=
  add y (fun v => if v = pivot (depth v) ∧ depth v ≠ 0 then feed w (depth v) else false)

theorem root_unchanged (y : Field) (w : Word n) :
    toggleShells y w root = y root := by simp [toggleShells,depth,RecordKnot.add]

theorem read_add (x y : Field) (t : ℕ) :
    signal (RecordKnot.add x y) t = xor (signal x t) (signal y t) := by
  change ((step^[t]) (combine (x,x) (y,y))).2 root = _
  rw [run_add]
  rfl

theorem local_signal (x y : Field) (t : ℕ) (h : ∀ v, depth v ≤ t → x v = y v) :
    signal x t = signal y t := by
  have a : bit (signal x t) = bit (signal y t) := by
    rw [ball_read,ball_read]
    apply sum_congr rfl
    intro v hv
    rw [h _ ((sites_spec _ _).mp hv)]
  cases e : signal x t <;> cases d : signal y t <;> simp [bit,e,d] at a ⊢

noncomputable def sample (y : Field) (w : Word n) : Word n :=
  patternOf (signal (toggleShells y w)) n

theorem shell_bijection (y : Field) (onRoot : y root = true) (n : ℕ) :
    Bijective (sample y (n:=n)) := by
  refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_,rfl⟩
  intro w
  let u := fun k => xor (signal y k) (feed w k)
  have z : u 0 = false := by
    change xor (y root) true = false
    rw [onRoot]; rfl
  let a := patternOf (delta u) n
  have e (v : Site) (h : depth v ≤ n) :
      toggleShells y a v = RecordKnot.add y (initialise u) v := by
    simp only [toggleShells,RecordKnot.add,initialise]
    cases eq : depth v with
    | zero => simp [delta,z]
    | succ k =>
      have lt : k < n := by omega
      simp [feed,lt,a,patternOf]
  refine ⟨a,?_⟩
  funext i
  change signal (toggleShells y a) (i.val+1) = w i
  rw [local_signal _ (RecordKnot.add y (initialise u)) _
        (fun v h => e v (by omega)),read_add,realise_stream]
  simp [u,feed_at]

-- The visible pulse means that the display has departed from one.
def pulse (H : ℕ) (u : Stream) (t : ℕ) := phase H u t = some 0

theorem pulse_display (H : ℕ) (u : Stream) (hu : u 0 = true) (t : ℕ) :
    pulse H u t ↔ (controller H).out (move (controller H) none u t) = false := by
  have a := departure H u t
  rw [hu] at a
  change (_ ≠ true ↔ true = true ∧ pulse H u t) at a
  simpa [controller] using a.symm

def fits (H : ℕ) (e u : Stream) (n : ℕ) :=
  ∀ t ≤ n, pulse H u t ↔ e t = true

def choices (H : ℕ) (e : Stream) (t : ℕ) : Finset Bool :=
  univ.filter fun b => mask H b (tick H (KnotSchedule.code H (KnotSchedule.age e t))) = KnotSchedule.code H (KnotSchedule.age e (t+1))

def inputs (H : ℕ) (e : Stream) (n : ℕ) : Finset (Word n) :=
  Fintype.piFinset (fun i : Fin n => choices H e i.val)

theorem same_step (H : ℕ) (r : Cells H) (b c : Bool)
    (h : mask H b r = some 0 ↔ mask H c r = some 0) :
    mask H b r = mask H c r := by
  by_cases z : r = none
  · subst r; cases b <;> cases c <;> simp_all [mask]
  by_cases s : r = some 0
  · subst r; cases b <;> cases c <;> simp_all [mask]
  cases b <;> cases c <;> simp [mask,Equiv.swap_apply_def,z,s]

theorem read_code (H : ℕ) (pos : 0 < H) (e : Stream) (h : e 0 = true) (t : ℕ) :
    KnotSchedule.code H (KnotSchedule.age e t) = some 0 ↔ e t = true := by
  rw [zero_code H pos]
  cases t with
  | zero => simp [KnotSchedule.age,h]
  | succ t => simp [KnotSchedule.age]

theorem forced_phase (H : ℕ) (pos : 0 < H) (e u : Stream) (h : allowed H e)
    (fitsAll : fits H e u n) (t : ℕ) (ht : t ≤ n) :
    phase H u t = KnotSchedule.code H (KnotSchedule.age e t) := by
  induction t with
  | zero => simp [phase,KnotSchedule.code,pos,KnotSchedule.age]
  | succ t ih =>
    obtain ⟨b,a⟩ := available H pos e h t
    have hit := (fitsAll (t+1) ht).trans (read_code H pos e h.1 _).symm
    unfold pulse at hit
    rw [phase,ih (by omega),← a] at hit ⊢
    exact same_step _ _ _ _ hit

theorem exact_inputs (H : ℕ) (pos : 0 < H) (e u : Stream) (h : allowed H e) (n : ℕ) :
    patternOf u n ∈ inputs H e n ↔ fits H e u n := by
  simp only [inputs,Fintype.mem_piFinset,choices,mem_filter,mem_univ,true_and,patternOf]
  constructor
  · intro a t ht
    have trace : phase H u t = KnotSchedule.code H (KnotSchedule.age e t) := by
      induction t with
      | zero => simp [phase,KnotSchedule.code,pos,KnotSchedule.age]
      | succ t ih =>
        rw [phase,ih (by omega)]
        exact a ⟨t,ht⟩
    rw [pulse,trace,read_code H pos e h.1]
  · intro a i
    have f := forced_phase H pos e u h a (i.val+1) i.isLt
    rw [phase,forced_phase H pos e u h a i.val i.isLt.le] at f
    exact f

-- The H-1 transitions just after each pulse have two possible inputs.
-- Every remaining transition has only one input for a prescribed movie.
def freeStep (H : ℕ) (e : Stream) (t : ℕ) : ℕ :=
  if KnotSchedule.age e t + 1 < H then 1 else 0

theorem count_choices (H : ℕ) (pos : 0 < H) (e : Stream) (h : allowed H e) (t : ℕ) :
    (choices H e t).card = 2 ^ freeStep H e t := by
  obtain ⟨b,hb⟩ := available H pos e h t
  let d := KnotSchedule.age e t
  let z := tick H (KnotSchedule.code H d)
  have mem (a : Bool) : a ∈ choices H e t ↔ mask H a z = mask H b z := by
    simp only [choices,mem_filter,mem_univ,true_and,z,d,hb]
  by_cases lt : d+1 < H
  · have k : z = some ((d+1 : ℕ) : ZMod H) := by
      simp [z,KnotSchedule.code,show d < H by omega,tick]
    have all : choices H e t = univ := by
      ext a
      rw [mem,k,ordinary H _ _ (by omega) lt,ordinary H _ _ (by omega) lt]
      simp
    rw [all,freeStep,ite_eq_left lt]
    simp
  · have tags : z = none ∨ z = some 0 := by
      by_cases a : d < H
      · right
        have eq : (d : ZMod H) + 1 = 0 := by
          rw [← Nat.cast_add_one,show d+1 = H by omega,ZMod.natCast_self]
        simp [z,KnotSchedule.code,a,tick,eq]
      · left
        simp [z,KnotSchedule.code,a,tick]
    have one : choices H e t = {b} := by
      ext a
      rw [mem,mem_singleton]
      rcases tags with eq|eq <;> rw [eq] <;> cases a <;> cases b <;> simp [mask]
    rw [one,freeStep,ite_eq_right lt,card_singleton,pow_zero]

def hits (e : Stream) (n : ℕ) := ∑ i ∈ range n, if e (i+1) then 1 else 0
def freeBits (H : ℕ) (e : Stream) (n : ℕ) := ∑ i ∈ range n, freeStep H e i

theorem count_free (H : ℕ) (e : Stream) (h : allowed H e) (n : ℕ) :
    freeBits H e n = hits e n * (H-1) + min (H-1) (KnotSchedule.age e n) := by
  induction n with
  | zero => simp [freeBits,hits,KnotSchedule.age]
  | succ n ih =>
    have f : freeBits H e (n+1) = freeBits H e n + freeStep H e n := sum_range_succ _ _
    have g : hits e (n+1) = hits e n + if e (n+1) then 1 else 0 := sum_range_succ _ _
    rw [f,g,ih,freeStep,KnotSchedule.age]
    by_cases a : e (n+1) = true
    · obtain ⟨le,prev⟩ := previous e h.1 n
      have k := h.2 _ _ (by omega : n - KnotSchedule.age e n < n+1) prev a
      have late : ¬ KnotSchedule.age e n + 1 < H := by omega
      simp only [a,late,ite_false,ite_true,Nat.add_mul,one_mul]
      omega
    · rw [ite_eq_right a,ite_eq_right a]
      simp only [Nat.add_zero]
      split <;> omega

theorem movie_count (H : ℕ) (pos : 0 < H) (e : Stream) (h : allowed H e) (n : ℕ) :
    (inputs H e n).card = 2 ^ (hits e n * (H-1) + min (H-1) (KnotSchedule.age e n)) := by
  rw [inputs,Fintype.card_piFinset,Fin.prod_univ_eq_prod_range (fun i => (choices H e i).card)]
  simp only [count_choices H pos e h]
  rw [prod_pow_eq_pow_sum,← count_free H e h,freeBits]

theorem bridge_count (H : ℕ) (pos : 0 < H) (e : Stream) (h : allowed H e) (n : ℕ)
    (last : e n = true) : (inputs H e n).card = 2 ^ (hits e n * (H-1)) := by
  have zero : KnotSchedule.age e n = 0 := by
    cases n with
    | zero => rfl
    | succ n => simp [KnotSchedule.age,last]
  simp [movie_count H pos e h,zero]

-- Reverse the finite word, with no more pulses beyond the observed end.
def flip (n : ℕ) (e : Stream) : Stream := fun t => if t ≤ n then e (n-t) else false

theorem flip_allowed (H : ℕ) (e : Stream) (h : allowed H e) (n : ℕ)
    (last : e n = true) : allowed H (flip n e) := by
  refine ⟨by simp [flip,last],?_⟩
  intro t k lt a b
  by_cases p : k ≤ n
  · rw [flip,ite_eq_left p] at b
    rw [flip,ite_eq_left (by omega : t ≤ n)] at a
    have c := h.2 (n-k) (n-t) (by omega) b a
    omega
  · simp [flip,p] at b

theorem hits_reflect (e : Stream) (start : e 0 = true) (n : ℕ) (last : e n = true) :
    hits (flip n e) n = hits e n := by
  let v (w : Stream) := fun i => if w i then (1 : ℕ) else 0
  have both (w : Stream) (a : w 0 = true) :
      (∑ i ∈ range (n+1), v w i) = hits w n + 1 := by
    rw [sum_range_succ']
    simp [v,hits,a]
  have eq : (∑ i ∈ range (n+1), v (flip n e) i) = ∑ i ∈ range (n+1), v e i := by
    rw [← sum_range_reflect (v e) (n+1)]
    refine sum_congr rfl ?_
    intro i hi
    have a : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
    simp [v,flip,a]
  rw [both _ (by simp [flip,last]),both e start] at eq
  omega

theorem reversible_word (H : ℕ) (pos : 0 < H) (e : Stream) (h : allowed H e)
    (n : ℕ) (last : e n = true) :
    (inputs H (flip n e) n).card = (inputs H e n).card := by
  rw [bridge_count H pos _ (flip_allowed H e h n last) n (by simp [flip,h.1]),
      bridge_count H pos e h n last,hits_reflect e h.1 n last]

end DeepThought.KnotArrow
