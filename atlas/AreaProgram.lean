import AreaReset

/-! Two fixed compass words suffice for arbitrary finite permutations of
a protected register at the exact storage bound. Each directional move
has an inverse. All instructions start and end at the prepared phase. -/
namespace DeepThought.AreaProgram
open DeepThought.AreaPlanes DeepThought.AreaReset Function Finset
open scoped Classical
noncomputable section

variable {k m : ℕ} {I Q : Type} [Fintype I]

-- A machine-independent compiler target. Seq executes the left script
-- first. Instructions are fixed, with no access to the register value.
inductive Script where
  | skip
  | advance
  | exchange
  | seq (s t : Script)

def exec (k : ℕ) : Script → ZMod k → ZMod k
  | .skip => id
  | .advance => fun x => x + 1
  | .exchange => Equiv.swap 0 1
  | .seq s t => exec k t ∘ exec k s

def Builds (f : ZMod k → ZMod k) : Prop := ∃ s, exec k s = f

theorem chain {f g : ZMod k → ZMod k} (h : Builds f) (l : Builds g) : Builds (g ∘ f) := by
  obtain ⟨s,rfl⟩ := h
  obtain ⟨t,rfl⟩ := l
  exact ⟨.seq s t,rfl⟩

theorem add_steps (n : ℕ) : Builds (fun x : ZMod k => x + n) := by
  induction n with
  | zero => exact ⟨.skip,by ext; simp [exec]⟩
  | succ n ih =>
    simpa [comp_def,add_assoc] using
      chain ih (show Builds (fun x : ZMod k => x+1) from ⟨.advance,rfl⟩)

theorem conjugate (p : Equiv.Perm (ZMod k)) (x y : ZMod k)
    (l : Builds p.symm) (r : Builds p) (h : Builds (Equiv.swap x y)) :
    Builds (Equiv.swap (p x) (p y)) := by
  have e : (p ∘ (Equiv.swap x y ∘ p.symm)) = Equiv.swap (p x) (p y) := by
    funext z
    obtain ⟨a,rfl⟩ := p.surjective z
    simp [Equiv.swap_apply_def,apply_ite p]
  rw [← e]
  exact chain (chain l h) r

theorem adjacent [NeZero k] (a : ZMod k) : Builds (Equiv.swap a (a+1)) := by
  have pos : Builds (Equiv.addRight a) := by
    simpa [Equiv.addRight,comp_def] using add_steps (k:=k) a.val
  have neg : Builds (Equiv.addRight a).symm := by
    simpa [Equiv.addRight,sub_eq_add_neg] using add_steps (k:=k) (-a).val
  simpa [add_comm] using conjugate (Equiv.addRight a) 0 1 neg pos ⟨.exchange,rfl⟩

theorem extend_swap {x y z : ZMod k} (l : Builds (Equiv.swap x y))
    (r : Builds (Equiv.swap y z)) : Builds (Equiv.swap x z) := by
  by_cases e : x = z
  · subst z
    exact ⟨.skip,by ext; simp [exec]⟩
  by_cases b : x = y
  · simpa [b] using r
  have t := conjugate (Equiv.swap y z) x y (by simpa using r) r l
  simpa [Equiv.swap_apply_of_ne_of_ne b e] using t

theorem transposition [NeZero k] (x y : ZMod k) : Builds (Equiv.swap x y) := by
  have step (n : ℕ) : Builds (Equiv.swap x (x+n)) := by
    induction n with
    | zero => exact ⟨.skip,by ext; simp [exec]⟩
    | succ n ih => simpa [add_assoc] using extend_swap ih (adjacent (x+(n : ZMod k)))
  simpa using step (y-x).val

theorem compile [NeZero k] (p : Equiv.Perm (ZMod k)) : Builds p := by
  induction p using Equiv.Perm.swap_induction_on' with
  | one => exact ⟨.skip,rfl⟩
  | mul_swap p x y _ ih => exact chain (f:=Equiv.swap x y) (g:=p) (transposition x y) ih


abbrev Device (I : Type) (m k : ℕ) := Cell I m × ZMod k

-- Read the arrival phase on a positive step and the departure phase
-- on its reverse. This makes the gates inverse at every state.
def control (k : ℕ) (x z : ZMod m) : Equiv.Perm (ZMod k) :=
  if x = 1 ∧ z = 0 then Equiv.addRight 1
  else if x = 0 ∧ z = 1 then Equiv.swap 0 1 else Equiv.refl _

def gate (k : ℕ) (i : I) (x : Vec I m) (z : ZMod m) (y : I → ℤ) : Equiv.Perm (ZMod k) :=
  if 0 < y i then control k (x i) (z + pairing x (red m y))
  else if y i < 0 then (control k (x i) z).symm else Equiv.refl _

def device (m k : ℕ) (i : I) : Reader I (Device I m k) where
  hor x s := ((meter I m).hor x s.1,s.2)
  ver y s := ((meter I m).ver y s.1,gate k i s.1.1 s.1.2 y s.2)

def home (I : Type) (m : ℕ) (j : ZMod k) : Device I m k := ((0,0),j)

theorem projection {i : I} {p q : Device I m k} {d : Grid I} {a : ZMod m}
    (h : Walk m (device m k i) p q d a) : Walk m (meter I m) p.1 q.1 d a := by
  induction h with
  | idle => exact Walk.idle _
  | hor => exact Walk.hor _ _
  | ver => exact Walk.ver _ _
  | join _ _ ih ig => exact ih.join ig

theorem correct (i : I) (m k : ℕ) (j : ZMod k) :
    Detects m (device m k i) (home I m j) (fun r => r.1.2 = 0) :=
  fun _ _ h => achieves I m _ _ (projection h)

theorem count [NeZero m] [NeZero k] :
    Fintype.card (Device I m k) = k * m^(Fintype.card I+1) :=
  counted_size

theorem reversal (i : I) (m k : ℕ) (v : I → ℤ) :
    LeftInverse ((device m k i).hor (-v)) ((device m k i).hor v) ∧
    LeftInverse ((device m k i).ver (-v)) ((device m k i).ver v) := by
  have neg : red m (-v) = -red m v := by ext; simp [red]
  have inv (x : Vec I m) : pairing x (red m (-v)) = -pairing x (red m v) := by
    simp [neg,pairing,sum_neg_distrib]
  constructor
  · rintro ⟨⟨x,z⟩,j⟩
    simp [device,meter,neg]
  · rintro ⟨⟨x,z⟩,j⟩
    rcases lt_trichotomy (v i) 0 with h|h|h
    · simp [device,meter,gate,inv,h,not_lt.mpr h.le]
    · simp [device,meter,gate,inv,h]
    · simp [device,meter,gate,inv,h,not_lt.mpr h.le]

theorem protected_action {i : I} {f g : Device I m k → Device I m k}
    {d : Grid I} {a : ZMod m} (w : Walk m (parallel (device m k i)) f g d a)
    (inj : Injective f) : Injective g := by
  induction w with
  | idle => exact inj
  | hor _ x => exact (reversal i m k x).1.injective.comp inj
  | ver _ y => exact (reversal i m k y).2.injective.comp inj
  | join _ _ ih ig => exact ig (ih inj)

-- Both instruction words are comprised solely of signed unit moves.
def advance (U : Reader I Q) (i : I) (m : ℕ) : Q → Q :=
  (U.ver (-axis i))^[m] ∘ U.hor (-axis i) ∘ (U.ver (axis i))^[m] ∘ U.hor (axis i)

def exchange (U : Reader I Q) (i : I) : Q → Q :=
  U.ver (-axis i) ∘ U.hor (-axis i) ∘ U.ver (-axis i) ∘ U.hor (axis i) ∘
    U.ver (axis i) ∘ U.hor (-axis i) ∘ U.ver (axis i) ∘ U.hor (axis i)

theorem vertical (U : Reader I Q) (v : I → ℤ) (n : ℕ) :
    Action m U (U.ver v)^[n] (0,n • v) 0 := by
  induction n with
  | zero =>
    rw [zero_smul]
    exact Walk.idle _
  | succ n ih =>
    have h : Action m U (U.ver v) (0,v) 0 := Walk.ver _ _
    rw [iterate_succ',succ_nsmul]
    simpa [Prod.mk_add_mk,red,pairing] using sequence ih h

theorem advance_quiet (U : Reader I Q) (i : I) (m : ℕ) : Quiet m U (advance U i m) := by
  have e : Action m U (U.hor (axis i)) (axis i,0) 0 := Walk.hor _ _
  have w : Action m U (U.hor (-axis i)) (-axis i,0) 0 := Walk.hor _ _
  have h := sequence (sequence (sequence e (vertical U (axis i) m)) w) (vertical U (-axis i) m)
  unfold Quiet
  simpa [advance,comp_assoc,Prod.mk_add_mk,smul_neg,red,pairing,
    show (0 : Grid I) = (0,0) from rfl] using h

theorem exchange_quiet (U : Reader I Q) (i : I) (m : ℕ) : Quiet m U (exchange U i) := by
  have e : Action m U (U.hor (axis i)) (axis i,0) 0 := Walk.hor _ _
  have w : Action m U (U.hor (-axis i)) (-axis i,0) 0 := Walk.hor _ _
  have n : Action m U (U.ver (axis i)) (0,axis i) 0 := Walk.ver _ _
  have s : Action m U (U.ver (-axis i)) (0,-axis i) 0 := Walk.ver _ _
  have h := sequence (sequence (sequence (sequence e n) w) n)
    (sequence (sequence (sequence e s) w) s)
  unfold Quiet
  simpa [exchange,comp_assoc,Prod.mk_add_mk,show (0 : Grid I) = (0,0) from rfl,
    pairing,red,sum_neg_distrib] using h


-- On a single axis these two formulas expose the clock gating.
def unitVec (m : ℕ) (i : I) := red m (axis i)

theorem north (i : I) (x : Vec I m) (z : ZMod m) (j : ZMod k) :
    (device m k i).ver (axis i) ((x,z),j) =
      ((x,z+x i),control k (x i) (z+x i) j) := by
  simp [device,meter,gate,pairing,red,axis,mul_ite]

theorem south (i : I) (x : Vec I m) (z : ZMod m) (j : ZMod k) :
    (device m k i).ver (-axis i) ((x,z),j) =
      ((x,z-x i),(control k (x i) z).symm j) := by
  simp [device,meter,gate,pairing,red,axis,mul_ite,sub_eq_add_neg]

omit [Fintype I] in
theorem self_unit (m : ℕ) (i : I) : unitVec m i i = 1 := by simp [unitVec,red,axis]

theorem east (i : I) (z : ZMod m) (j : ZMod k) :
    (device m k i).hor (axis i) ((0,z),j) = ((unitVec m i,z),j) := by
  simp [device,meter,unitVec]

theorem west (i : I) (z : ZMod m) (j : ZMod k) :
    (device m k i).hor (-axis i) ((unitVec m i,z),j) = ((0,z),j) := by
  have neg : red m (-axis i) = -unitVec m i := by ext; simp [unitVec,red]
  simp [device,meter,neg]

section Instructions
variable [Fact (1 < m)]

theorem climb (i : I) (j : ZMod k) (n : ℕ) (h : n < m) :
    ((device m k i).ver (axis i))^[n] ((unitVec m i,0),j) =
      ((unitVec m i,(n : ZMod m)),j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have nz : (n.succ : ZMod m) ≠ 0 :=
      fun e => Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) h ((ZMod.natCast_eq_zero_iff _ _).mp e)
    rw [iterate_succ_apply',ih (by omega),north,self_unit,← Nat.cast_succ]
    rw [Nat.cast_succ] at nz
    simp [control,nz]

theorem wrap (i : I) (j : ZMod k) :
    ((device m k i).ver (axis i))^[m] ((unitVec m i,0),j) =
      ((unitVec m i,0),j+1) := by
  have pos : 1 < m := Fact.out
  have e : (m-1).succ=m := by omega
  have z : ((m-1 : ℕ) : ZMod m) + 1 = 0 := by
    rw [← Nat.cast_succ,e,ZMod.natCast_self]
  have it (f : Device I m k → Device I m k) : f^[m] = f ∘ f^[m-1] := by rw [← iterate_succ',e]
  rw [it,comp_apply,climb i j _ (by omega),north,self_unit,z]
  simp [control]

theorem rest (i : I) (j : ZMod k) (n : ℕ) :
    ((device m k i).ver (-axis i))^[n] ((0,0),j) = ((0,0),j) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply',ih,south]; simp [control]

theorem advance_result (i : I) (j : ZMod k) :
    advance (device m k i) i m (home I m j) = home I m (j+1) := by
  simp only [home,advance,comp_apply,east,wrap,west,rest]

theorem exchange_result (i : I) (j : ZMod k) :
    exchange (device m k i) i (home I m j) = home I m (Equiv.swap 0 1 j) := by
  simp only [home,exchange,comp_apply,east,north,west,south,self_unit,Pi.zero_apply,
    zero_add,add_zero,sub_self]
  simp [control]

end Instructions


-- Proof of compilation and matching the stable memory bound. Word
-- semantics on the whole machine are independent of the input value.
def enact (U : Reader I Q) (i : I) (m : ℕ) : Script → Q → Q
  | .skip => id
  | .advance => advance U i m
  | .exchange => exchange U i
  | .seq s t => enact U i m t ∘ enact U i m s

theorem quiet_script (U : Reader I Q) (i : I) (m : ℕ) (s : Script) :
    Quiet m U (enact U i m s) := by
  induction s with
  | skip => exact Walk.idle _
  | advance => exact advance_quiet U i m
  | exchange => exact exchange_quiet U i m
  | seq _ _ hs ht => exact compose hs ht

section Matched
variable [Fact (1 < m)]

theorem executes (i : I) (s : Script) (j : ZMod k) :
    enact (device m k i) i m s (home I m j) = home I m (exec k s j) := by
  induction s generalizing j with
  | skip => rfl
  | advance => exact advance_result i j
  | exchange => exact exchange_result i j
  | seq _ _ hs ht => simp only [enact,exec,comp_apply,hs,ht]

variable [NeZero k]

theorem programmable (m : ℕ) [Fact (1 < m)] (i : I) (p : Equiv.Perm (ZMod k)) :
    ∃ f, Quiet m (device m k i) f ∧ ∀ j, f (home I m j) = home I m (p j) := by
  obtain ⟨s,e⟩ := compile p
  exact ⟨_,quiet_script _ i m s,fun j => by rw [executes,e]⟩

theorem retained (i : I) (j : ZMod k) : Retains k m (device m k i) (home I m j) := by
  let w := fun l : Fin k => home I m (l.val : ZMod k)
  have inj : Injective w := by
    intro u v h
    have e : (u.val : ZMod k) = v.val := congrArg Prod.snd h
    apply Fin.ext
    simpa [ZMod.val_natCast,Nat.mod_eq_of_lt u.isLt,Nat.mod_eq_of_lt v.isLt]
      using congrArg ZMod.val e
  refine ⟨w,fun l => ?_,fun h => (protected_action h injective_id).comp inj⟩
  obtain ⟨f,hf,e⟩ := programmable m i (Equiv.swap j (l.val : ZMod k))
  have path := evaluate hf (home I m j)
  rw [e,Equiv.swap_apply_left] at path
  exact path

theorem prepared (i : I) (j : ZMod k) : Stable m (device m k i) (home I m j) :=
  permutation_stable (fun _ h => protected_action h injective_id) _

end Matched


-- A second plane can execute exactly the same paths with the same area
-- dynamics, bypassing both private gates.
section Routing
variable {i r : I} (ne : i ≠ r)

theorem home_projection {i : I} {f : Device I m k → Device I m k}
    (h : Quiet m (device m k i) f) (j : ZMod k) :
    (f (home I m j)).1 = (0,0) := by
  have p := transport (projection (evaluate h (home I m j)))
  exact Prod.ext (by rw [p.1]; ext; simp [home,red]) (by rw [p.2]; simp [home,pairing])


theorem bypass_ver (v : I → ℤ) (hv : v i = 0) (s : Device I m k) :
    ((device m k i).ver v s).2 = s.2 := by
  simp [device,gate,hv]

include ne
theorem bypass (m k : ℕ) (s : Script) (x : Device I m k) :
    (enact (device m k i) r m s x).2 = x.2 := by
  have ver (v : I → ℤ) (hv : v i = 0) (n : ℕ) (p : Device I m k) :
      (((device m k i).ver v)^[n] p).2 = p.2 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply',bypass_ver v hv,ih]
  have pos : axis r i = 0 := by simp [axis,ne]
  have neg : (-axis r) i = 0 := by simp [pos]
  have hor (v : I → ℤ) (p : Device I m k) : ((device m k i).hor v p).2 = p.2 := rfl
  induction s generalizing x with
  | skip => rfl
  | advance => simp only [enact,advance,comp_apply,hor,ver _ neg,ver _ pos]
  | exchange =>
    simp only [enact,exchange,comp_apply,hor,bypass_ver _ neg,bypass_ver _ pos]
  | seq _ _ hs ht => simp only [enact,comp_apply,hs,ht]

theorem bypass_result (s : Script) (j : ZMod k) :
    enact (device m k i) r m s (home I m j) = home I m j :=
  Prod.ext (home_projection (quiet_script _ r m s) j) (bypass ne m k s _)

end Routing

inductive Dir where
  | E | W | N | S

def step (U : Reader I Q) (r : I) : Dir → Q → Q
  | .E => U.hor (axis r)
  | .W => U.hor (-axis r)
  | .N => U.ver (axis r)
  | .S => U.ver (-axis r)

def view (r : I) (p : Device I m k) := (p.1.1 r,p.1.2)

def nextView (d : Dir) (p : ZMod m × ZMod m) : ZMod m × ZMod m :=
  match d with
  | .E => (p.1+1,p.2)
  | .W => (p.1-1,p.2)
  | .N => (p.1,p.2+p.1)
  | .S => (p.1,p.2-p.1)

theorem public_move (i r : I) (d : Dir) (p : Device I m k) :
    view r (step (device m k i) r d p) = nextView d (view r p) := by
  cases d <;> simp [view,step,device,meter,nextView,axis,red,pairing,mul_ite,sub_eq_add_neg]

def trace (i r : I) (m k : ℕ) : List Dir → Device I m k → List (ZMod m × ZMod m)
  | [], _ => []
  | d :: ds, p =>
    let q := step (device m k i) r d p
    view r q :: trace i r m k ds q

-- Even per-move samples of the local horizontal position and global
-- phase cannot tell which plane performed a given sequence of moves.
theorem trace_equal (i r s : I) (ds : List Dir) (p q : Device I m k)
    (e : view r p = view s q) : trace i r m k ds p = trace i s m k ds q := by
  induction ds generalizing p q with
  | nil => rfl
  | cons d ds ih =>
    have h : view r (step (device m k i) r d p) = view s (step (device m k i) s d q) := by
      rw [public_move,public_move,e]
    exact congrArg₂ List.cons h (ih _ _ h)


-- The same two direction strings occupy every frame. The only input
-- that varies between programs is the choice of plane for each string.
def runDirs (U : Reader I Q) (r : I) : List Dir → Q → Q
  | [] => id
  | d :: ds => runDirs U r ds ∘ step U r d

omit [Fintype I] in
theorem run_append (U : Reader I Q) (r : I) (xs ys : List Dir) :
    runDirs U r (xs ++ ys) = runDirs U r ys ∘ runDirs U r xs := by
  induction xs with
  | nil => rfl
  | cons d ds ih => simp [runDirs,ih,comp_assoc]

omit [Fintype I] in
theorem runs (U : Reader I Q) (r : I) (n : ℕ) (d : Dir) :
    runDirs U r (List.replicate n d) = (step U r d)^[n] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,runDirs,ih,iterate_succ]

def first (m : ℕ) : List Dir :=
  [.E] ++ List.replicate m .N ++ [.W] ++ List.replicate m .S

def second : List Dir := [.E,.N,.W,.N,.E,.S,.W,.S]

omit [Fintype I] in
theorem words (U : Reader I Q) (r : I) (m : ℕ) :
    runDirs U r (first m) = advance U r m ∧ runDirs U r second = exchange U r := by
  constructor
  · unfold first
    rw [run_append,run_append,run_append,runs,runs]
    rfl
  · rfl

inductive Op where
  | hold | addOne | swapPair

def command (k : ℕ) : Op → ZMod k → ZMod k
  | .hold => id
  | .addOne => fun j => j+1
  | .swapPair => Equiv.swap 0 1

def slots (i r : I) : Op → I × I
  | .hold => (r,r)
  | .addOne => (i,r)
  | .swapPair => (r,i)

def frame (i r : I) (o : Op) (s : Device I m k) :
    Device I m k × List (ZMod m × ZMod m) :=
  let u := (slots i r o).1
  let v := (slots i r o).2
  let t := runDirs (device m k i) u (first m) s
  (runDirs (device m k i) v second t, trace i u m k (first m) s ++ trace i v m k second t)

def samples (i : I) (m k : ℕ) :=
  trace i i m k (first m) (home I m 0) ++ trace i i m k second (home I m 0)

theorem one_frame [Fact (1 < m)] {i r : I} (ne : i ≠ r) (o : Op) (j : ZMod k) :
    frame i r o (home I m j) = (home I m (command k o j),samples i m k) := by
  have a (l : ZMod k) : advance (device m k i) r m (home I m l) = home I m l :=
    bypass_result ne .advance l
  have b (l : ZMod k) : exchange (device m k i) r (home I m l) = home I m l :=
    bypass_result ne .exchange l
  have same (u : I) (ds : List Dir) (l : ZMod k) :
      trace i u m k ds (home I m l) = trace i i m k ds (home I m 0) :=
    trace_equal i u i ds _ _ rfl
  cases o <;> simp only [frame,slots,(words _ _ m).1,(words _ _ m).2,command,
    a,b,advance_result,exchange_result,samples,id_eq] <;>
    refine Prod.ext rfl ?_ <;> exact congrArg₂ List.append (same _ _ _) (same _ _ _)

def tape (i r : I) : List Op → Device I m k → Device I m k × List (ZMod m × ZMod m)
  | [], s => (s,[])
  | o :: os, s =>
    let (t,x) := frame i r o s
    let (u,y) := tape i r os t
    (u,x++y)

def compute (k : ℕ) : List Op → ZMod k → ZMod k
  | [] => id
  | o :: os => compute k os ∘ command k o

theorem tape_law [Fact (1 < m)] {i r : I} (ne : i ≠ r) (os : List Op) (j : ZMod k) :
    tape i r os (home I m j) = (home I m (compute k os j),
      (List.replicate os.length (samples i m k)).flatten) := by
  induction os generalizing j with
  | nil => rfl
  | cons o os ih =>
    simp only [tape,one_frame ne,ih,compute,comp_apply,List.length_cons,
      List.replicate_succ,List.flatten_cons]

theorem compute_append (k : ℕ) (u v : List Op) :
    compute k (u++v) = compute k v ∘ compute k u := by
  induction u with
  | nil => rfl
  | cons x u ih => simp [compute,ih,comp_assoc]

theorem serialize (s : Script) : ∃ os, ∀ k, compute k os = exec k s := by
  induction s with
  | skip => exact ⟨[],fun _ => rfl⟩
  | advance => exact ⟨[.addOne],fun _ => rfl⟩
  | exchange => exact ⟨[.swapPair],fun _ => rfl⟩
  | seq _ _ hs ht =>
    obtain ⟨u,hu⟩ := hs
    obtain ⟨v,hv⟩ := ht
    exact ⟨u++v,fun k => by rw [compute_append,hu,hv,exec]⟩

theorem uniform [Fact (1 < m)] [NeZero k] {i r : I} (ne : i ≠ r) :
    ∃ (n : ℕ) (record : List (ZMod m × ZMod m)), ∀ p : Equiv.Perm (ZMod k),
      ∃ os : List Op, os.length = n ∧ ∀ j, tape i r os (home I m j) =
        (home I m (p j),record) := by
  have one (p : Equiv.Perm (ZMod k)) : ∃ os, compute k os = p := by
    obtain ⟨s,e⟩ := compile p
    obtain ⟨os,h⟩ := serialize s
    exact ⟨os,(h k).trans e⟩
  choose w hw using one
  let n := ∑ p, (w p).length
  refine ⟨n,(List.replicate n (samples i m k)).flatten,fun p => ?_⟩
  have bound : (w p).length ≤ n :=
    single_le_sum (f:=fun q => (w q).length) (fun _ _ => Nat.zero_le _) (mem_univ p)
  let os := w p ++ List.replicate (n-(w p).length) Op.hold
  have len : os.length = n := by simp [os,Nat.add_sub_of_le bound]
  have pad (t : ℕ) : compute k (List.replicate t Op.hold) = id := by
    induction t with
    | zero => rfl
    | succ t ih => rw [List.replicate_succ,compute,ih]; rfl
  refine ⟨os,len,fun j => ?_⟩
  rw [tape_law ne,len]
  simp [os,compute_append,pad,hw]

end
end DeepThought.AreaProgram
