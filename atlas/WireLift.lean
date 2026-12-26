import WirePorts

/-! Put the history flag back into the reversible world. The one-bit
extension has two invariant copies of the wire. Consistency is preserved
and an inconsistent flag cannot relax into the consistent copy. -/
namespace DeepThought.WireLift
open WireClock WireEvents WireRecovery WireLag WireFlag WireRaw WirePorts
open scoped Classical
noncomputable section

variable {N k n : ℕ} {w : Word} {S : Set ℕ}

-- The flag just before the current row. Reconstruct it from the L
-- preceding updates, starting with the ordinary reader's flag clear.
def history (n k : ℕ) (w : Word) := armed n k w (n+1)

theorem follows (s : Size N k n) (w : Word) :
    history n k (move w 1) = update n (history n k w) (view k w (n+1)) := by
  change armed n k (move w 1) (n+1) = armed n k w (n+1+1)
  apply Bool.eq_iff_iff.mpr
  rw [recent s,recent s]
  constructor
  · rintro ⟨m,f,lo,hi⟩
    rw [moved_row] at f
    exact ⟨1+m,f,by omega,by omega⟩
  · rintro ⟨m,f,lo,hi⟩
    refine ⟨m-1,?_,by omega,by omega⟩
    rw [moved_row,show 1+(m-1) = m by omega]
    exact f

def localRead (n : ℕ) (b : Bool) (v : Row k) := (pulse b v,report n b v)

theorem prepared (s : Size N k n) (h : Live N w) :
    localRead n (history n k w) (view k w (n+1)) = joint n k w := by
  apply Prod.ext
  · change pulse (armed n k w (n+1)) (view k w (n+1)) = changeBit n k w
    apply Bool.eq_iff_iff.mpr
    simp only [detects s h,changeBit,decide_eq_true_eq]
  · have e := exact_raw s w 0
    rw [Nat.zero_add,show move w 0 = w by rfl] at e
    exact e

-- Toggle at the entry into a full row and again on delivering a report.
-- Both decisions can be computed from fixed wire positions alone.
def control (n k : ℕ) (w : Word) :=
  if Full (view k w (n+1)) then changeBit n k w else (due n k w).isSome

def flip (c b : Bool) := if c then !b else b

theorem involutive (c : Bool) : Function.Involutive (flip c) := by
  intro b
  cases c <;> cases b <;> rfl

theorem control_taps (s : Size N k n) (h : Live N w) (mem : n ∈ S)
    (cov : Coverage N n k S) : control n k (mask n k S w) = control n k w := by
  simp only [control,changeBit,read_due s cov h,current,previous mem]

theorem toggles (s : Size N k n) (h : Live N w) :
    flip (control n k w) (history n k w) = history n k (move w 1) := by
  have both := prepared s h
  have c : changeBit n k w = pulse (history n k w) (view k w (n+1)) :=
    congrArg Prod.fst both.symm
  have d : due n k w = report n (history n k w) (view k w (n+1)) :=
    congrArg Prod.snd both.symm
  rw [follows s,control,c,d]
  cases history n k w <;> by_cases full : Full (view k w (n+1)) <;>
    by_cases r : ready n (view k w (n+1)) <;>
      simp [flip,update,full,r,pulse,report]

abbrev State (N : ℕ) := {x : Word // Live N x} × Bool

-- One motion of the combined wire and bit, invertible on the whole
-- product, including states with a wrong bit.
def evolve (s : Size N k n) : Equiv.Perm (State N) where
  toFun x := (⟨move x.1.val 1,moved x.1.property 1⟩,flip (control n k x.1.val) x.2)
  invFun y :=
    let u := move y.1.val (N+N-1)
    (⟨u,moved y.1.property _⟩,flip (control n k u) y.2)
  left_inv := by
    intro x
    have := s.cycle
    have e : move (move x.1.val 1) (N+N-1) = x.1.val := by
      funext t
      unfold move
      rw [show t+(N+N-1)+1 = t+(N+N) by omega,x.1.property.cycle]
    apply Prod.ext
    · exact Subtype.ext e
    · change flip (control n k (move (move x.1.val 1) (N+N-1))) _ = x.2
      rw [e]
      exact involutive _ _
  right_inv := by
    intro y
    have := s.cycle
    apply Prod.ext
    · apply Subtype.ext
      change move (move y.1.val (N+N-1)) 1 = y.1.val
      funext t
      unfold move
      rw [show t+1+(N+N-1) = t+(N+N) by omega,y.1.property.cycle]
    · exact involutive (control n k (move y.1.val (N+N-1))) y.2

def Aligned (n k : ℕ) (x : State N) := x.2 = history n k x.1.val

theorem conserved (s : Size N k n) (x : State N) :
    Aligned n k (evolve s x) ↔ Aligned n k x := by
  change flip (control n k x.1.val) x.2 = history n k (move x.1.val 1) ↔ _
  rw [← toggles s x.1.property]
  exact (involutive _).injective.eq_iff

theorem always (s : Size N k n) (x : State N) (t : ℕ) :
    Aligned n k ((evolve s)^[t] x) ↔ Aligned n k x := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply',conserved s,ih]

theorem local_forever (s : Size N k n) (x : State N) (a : Aligned n k x) (t : ℕ) :
    let y := (evolve s)^[t] x
    localRead n y.2 (view k y.1.val (n+1)) = joint n k y.1.val := by
  let y := (evolve s)^[t] x
  have e : y.2 = history n k y.1.val := (always s x t).mpr a
  rw [show (evolve s)^[t] x = y by rfl]
  exact (congrArg (fun b => localRead n b (view k y.1.val (n+1))) e).trans
    (prepared s y.1.property)


-- A permutation on a bit is specified by what it does to false.
-- Even specifying its action only on the correctly prepared bit
-- determines the action on both possible inputs.
theorem unique_control (s : Size N k n) (h : Live N w) (g : Equiv.Perm Bool)
    (correct : g (history n k w) = history n k (move w 1)) :
    g false = control n k w := by
  rw [← toggles s h] at correct
  have ne := g.injective.ne (by decide : false ≠ true)
  cases b : history n k w <;> cases c : control n k w <;>
    cases e : g false <;> simp_all [flip]

def decode (v : Row k) (c : Bool) : Bool × Option ℕ :=
  if Full v then (c,none) else (true,if c then some (trailing v) else none)

theorem decode_control (s : Size N k n) (h : Live N w) :
    decode (view k w (n+1)) (control n k w) = joint n k w := by
  have z := prepared s h
  unfold localRead at z
  have c : changeBit n k w = pulse (history n k w) (view k w (n+1)) :=
    congrArg Prod.fst z.symm
  have d : due n k w = report n (history n k w) (view k w (n+1)) :=
    congrArg Prod.snd z.symm
  unfold decode control joint
  rw [c,d]
  by_cases f : Full (view k w (n+1))
  · have no : ¬ ready n (view k w (n+1)) := by
      rintro ⟨j,_,zero⟩
      exact absurd (zero.symm.trans (f j)) (by decide)
    simp [f,report,no]
  cases history n k w <;> by_cases r : ready n (view k w (n+1)) <;>
    simp [f,pulse,report,r]

def Maintains (N n k : ℕ) (S : Set ℕ) :=
  ∃ g : Word → Equiv.Perm Bool, ∀ w, Live N w →
    g (mask n k S w) (history n k w) = history n k (move w 1)

theorem maintenance_iff (s : Size N k n) :
    Maintains N n k S ↔ n ∈ S ∧ Coverage N n k S := by
  have := s.cycle
  constructor
  · rintro ⟨g,ok⟩
    apply (joint_iff s).mp
    apply (WireReversible.factor (by omega : 0 < N) (mask n k S) (joint n k)).mpr
    refine ⟨fun o => decode (view k o (n+1)) (g o false),?_⟩
    intro x h
    dsimp only
    rw [current,unique_control s h _ (ok x h),decode_control s h]
  · rintro ⟨mem,cov⟩
    refine ⟨fun o => ⟨flip (control n k o),flip (control n k o),involutive _,involutive _⟩,?_⟩
    intro x h
    change flip (control n k (mask n k S x)) (history n k x) = _
    rw [control_taps s h mem cov,toggles s h]

end
end DeepThought.WireLift
