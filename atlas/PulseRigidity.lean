import ExchangePulse

namespace DeepThought.PulseRigidity
open ExchangePulse
open scoped Classical
noncomputable section

inductive Tag where
  | old | now | same | diff
  deriving DecidableEq
open Tag

def encode (x y : Trit) : Tag :=
  match x, y with
  | none,_ => old
  | _,none => now
  | some a, some b => if a = b then same else diff

def update (s : Tag) (off : Bool) : Tag :=
  match s with
  | old => same
  | now => old
  | same => if off then diff else now
  | diff => if off then same else diff

theorem quotient_rule (x y : Trit) (b : Bool) (hx : x = none → b = false)
    (hy : y = none → b = true) :
    encode y (digit (b = true) y x) = update (encode x y) b := by
  rcases x with _|(_|_) <;> rcases y with _|(_|_) <;> cases b <;>
    simp_all [digit,encode,update,Equiv.swap_apply_def]

def ok (s : Tag) (p q : Bool) : Bool :=
  match s with
  | old => !p && !q
  | now => p && q
  | _ => true

def rank : Tag → ℕ
  | same => 0
  | now => 1
  | diff => 2
  | old => 3

def lag : Tag → ℕ
  | now => 0
  | diff => 1
  | _ => 2

-- Strobe at pulses of the first endpoint, at indices 0 and 3.
-- The other endpoint may pulse at offsets 0,1,2,3, subject to legality.
def jump (s : Tag) (q r : Bool) := update (update (update s true) q) r

theorem table (s : Tag) (p q r w : Bool) :
    ok s true p → (q && r) = false →
    ok (update (update s true) q) false r →
    ok (jump s q r) true w →
    rank s ≤ rank (jump s q r) ∧
      (rank s = rank (jump s q r) →
       s = jump s q r ∧ (if lag s = 0 then p else if lag s = 1 then q else r) = true) := by
  cases s <;> decide +revert

variable {Ω : Type} (T : Equiv.Perm Ω) (U V : Ω → Bool) (s : Ω → Tag)

structure EdgeLaw : Prop where
  valid : ∀ x, ok (s x) (U x) (V x)
  evolve : ∀ x, s (T x) = update (s x) (U x || V x)
  gapU : ∀ x, U x = true → U (T x) = false
  gapV : ∀ x, V x = true → V (T x) = false

def locked (x : Ω) := ∃ k : ℕ, ∀ n : ℕ, U (T^[3*n+k] x) = true

theorem fragment (law : EdgeLaw T U V s) (x : Ω)
    (u : U x = true) (u3 : U ((T^3) x) = true) :
    rank (s x) ≤ rank (s ((T^3) x)) ∧
      (rank (s x) = rank (s ((T^3) x)) →
       s x = s ((T^3) x) ∧ V (T^[lag (s x)] x) = true) := by
  change U (T (T (T x))) = true at u3
  change rank (s x) ≤ rank (s (T (T (T x)))) ∧
    (rank (s x) = rank (s (T (T (T x)))) → s x = s (T (T (T x))) ∧ _)
  have u1 := law.gapU x u
  have u2 : U (T (T x)) = false := by
    cases h : U (T (T x)) with
    | false => rfl
    | true => exact (by rw [law.gapU _ h] at u3; contradiction)
  have ne : (V (T x) && V (T (T x))) = false := by
    cases h : V (T x) with
    | false => rfl
    | true => simp [law.gapV (T x) h]
  have a := law.valid x
  have b := law.valid (T (T x))
  have c := law.valid (T (T (T x)))
  simp only [law.evolve,u,u1,u2,u3,Bool.true_or,Bool.false_or] at a b c ⊢
  obtain ⟨le,eq⟩ := table _ _ _ _ _ a ne b c
  refine ⟨le,fun h => ⟨(eq h).1,?_⟩⟩
  have hit := (eq h).2
  cases hs : s x <;> simp [hs,lag] at hit ⊢ <;> exact hit

theorem strobe (law : EdgeLaw T U V s) (x : Ω) (k : ℕ)
    (u : ∀ n, U (T^[3*n+k] x) = true) (n : ℕ) :
    let y := T^[3*n+k] x
    let z := T^[3*(n+1)+k] x
    rank (s y) ≤ rank (s z) ∧ (rank (s y) = rank (s z) →
      s y = s z ∧ V (T^[lag (s y)] y) = true) := by
  have e : T^[3*(n+1)+k] x = (T^3) (T^[3*n+k] x) := by
    rw [show 3*(n+1)+k = 3 + (3*n+k) by omega,Function.iterate_add_apply]
    rfl
  have h := u (n+1)
  rw [e] at h
  dsimp only
  rw [e]
  exact fragment T U V s law _ (u n) h

-- A finite range already forces the rank to attain a maximum.
-- No recurrence of the full configuration is assumed.
theorem propagate (law : EdgeLaw T U V s) (x : Ω) (u : locked T U x) :
    locked T V x := by
  obtain ⟨k,h⟩ := u
  let f := fun n : ℕ => s (T^[3*n+k] x)
  have le : Monotone (fun n => rank (f n)) := monotone_nat_of_le_succ
    (fun n => (strobe T U V s law x k h n).1)
  let D := (Finset.range 4).filter (fun i => ∃ n, rank (f n) = i)
  have mem (n : ℕ) : rank (f n) ∈ D := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr ?_,n,rfl⟩
    cases f n <;> decide
  have nonempty : D.Nonempty := ⟨_,mem 0⟩
  obtain ⟨N,eN⟩ := (Finset.mem_filter.mp (D.max'_mem nonempty)).2
  have flat (n : ℕ) (hn : N ≤ n) : rank (f n) = rank (f N) := by
    apply le_antisymm _ (le hn)
    change rank (f n) ≤ rank (f N)
    rw [eN]
    exact D.le_max' _ (mem n)
  have same (n : ℕ) (hn : N ≤ n) : f n = f N := by
    have e := flat n hn
    cases a : f n <;> cases b : f N <;> simp [a,b,rank] at e ⊢
  refine ⟨3*N+k+lag (f N),?_⟩
  intro n
  have a : N ≤ n+N := by omega
  have eq := (flat _ a).trans (flat (n+N+1) (by omega)).symm
  have t := ((strobe T U V s law x k h (n+N)).2 eq).2
  change V (T^[lag (f (n+N))] (T^[3*(n+N)+k] x)) = true at t
  rw [same _ a,← Function.iterate_add_apply] at t
  rw [show 3*n+(3*N+k+lag (f N)) = lag (f N)+(3*(n+N)+k) by omega]
  exact t

-- Instantiate the abstract local law on the full exchange permutation.
variable {W E : Type} (inc : W → E → Prop)

def lamp (v : W) (z : Pair inc) : Bool := decide (hole inc z.val.2 v)
def symbol (i : E) (z : Pair inc) := encode (z.val.1 i) (z.val.2 i)

theorem gap (v : W) (z : Pair inc) (h : lamp inc v z = true) :
    lamp inc v (dynamics inc z) = false := by
  have a : hole inc z.val.2 v := of_decide_eq_true h
  exact decide_eq_false ((step inc z).property v a)

theorem edge (u v : W) (i : E) (ends : ∀ w, inc w i ↔ w = u ∨ w = v) :
    EdgeLaw (dynamics inc) (lamp inc u) (lamp inc v) (symbol inc i) := by
  have eu := (ends u).mpr (.inl rfl)
  have ev := (ends v).mpr (.inr rfl)
  refine ⟨?_,?_,gap inc u,gap inc v⟩
  · intro z
    have nil (e : z.val.1 i = none) :
        lamp inc u z = false ∧ lamp inc v z = false :=
      ⟨decide_eq_false (z.property u ⟨i,eu,e⟩),decide_eq_false (z.property v ⟨i,ev,e⟩)⟩
    have hit (e : z.val.2 i = none) :
        lamp inc u z = true ∧ lamp inc v z = true :=
      ⟨decide_eq_true ⟨i,eu,e⟩,decide_eq_true ⟨i,ev,e⟩⟩
    unfold symbol
    cases a : z.val.1 i with
    | none => simp [encode,ok,(nil a).1,(nil a).2]
    | some r =>
      cases b : z.val.2 i with
      | none => simp [encode,ok,(hit b).1,(hit b).2]
      | some t => by_cases e : r = t <;> simp [encode,e,ok]
  · intro z
    have off : block inc z.val.2 i ↔ (lamp inc u z || lamp inc v z) = true := by
      simp [block,ends,lamp,or_and_right,exists_or]
    change encode (z.val.2 i) (digit (block inc z.val.2 i) (z.val.2 i) (z.val.1 i)) = _
    rw [off]
    apply quotient_rule
    · intro h
      have m : ¬block inc z.val.2 i := by
        rintro ⟨w,k,f⟩
        exact z.property w ⟨i,k,h⟩ f
      exact Bool.eq_false_iff.mpr (mt off.mpr m)
    · intro h
      exact off.mp ⟨u,eu,i,eu,h⟩

theorem neighbour (u v : W) (i : E) (ends : ∀ w, inc w i ↔ w = u ∨ w = v)
    (z : Pair inc) (h : locked (dynamics inc) (lamp inc u) z) :
    locked (dynamics inc) (lamp inc v) z :=
  propagate _ _ _ _ (edge inc u v i ends) z h

-- Across an arbitrary finite path, the phase at the far end is
-- allowed to depend on the path and the initial configuration.
def adjacent (u v : W) := ∃ i, ∀ w, inc w i ↔ w = u ∨ w = v

theorem across (u v : W) (path : Relation.ReflTransGen (adjacent inc) u v)
    (z : Pair inc) (h : locked (dynamics inc) (lamp inc u) z) :
    locked (dynamics inc) (lamp inc v) z := by
  induction path with
  | refl => exact h
  | tail _ e ih =>
    obtain ⟨i,k⟩ := e
    exact neighbour inc _ _ i k z ih

theorem periodic_start [Fintype Ω] (x : Ω) (h : locked T U x) :
    ∃ i : ℕ, i < 3 ∧ ∀ n : ℕ, U (T^[3*n+i] x) = true := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k % 3, Nat.mod_lt _ (by decide), ?_⟩
  intro n
  have big : k ≤ orderOf T * k := Nat.le_mul_of_pos_left _ (orderOf_pos T)
  let j := n + orderOf T * k - k/3
  have e : 3*j+k = orderOf T * (k*3) + (3*n + k%3) := by
    unfold j
    rw [← mul_assoc]
    omega
  have q := hk j
  rw [e,Function.iterate_add_apply,Equiv.Perm.iterate_eq_pow,pow_mul,
      pow_orderOf_eq_one,one_pow] at q
  exact q

theorem incompatible [Fintype Ω] (x : Ω) (a : U x = false)
    (b : U (T x) = false) (c : U (T (T x)) = false) : ¬ locked T U x := by
  intro h
  obtain ⟨i,lt,p⟩ := periodic_start T U x h
  have q := p 0
  rw [Nat.mul_zero,zero_add] at q
  interval_cases i <;> simp [Function.iterate_succ_apply',a,b,c] at q

theorem destroy (v : W) (z : Pair inc)
    (d : ∀ i, inc v i → symbol inc i z = diff) :
    ¬hole inc z.val.1 v ∧ ¬hole inc z.val.2 v ∧
      ¬hole inc (step inc z).val.2 v := by
  have locald (i : E) (h : inc v i) :
      z.val.1 i ≠ none ∧ z.val.2 i ≠ none ∧ z.val.1 i ≠ z.val.2 i := by
    have f := d i h
    unfold symbol at f
    rcases a : z.val.1 i with _|(_|_) <;> rcases b : z.val.2 i with _|(_|_) <;>
      simp [a,b,encode] at f ⊢
  refine ⟨?_,?_,?_⟩
  · rintro ⟨i,k,t⟩
    exact (locald i k).1 t
  · rintro ⟨i,k,t⟩
    exact (locald i k).2.1 t
  · rintro ⟨i,k,t⟩
    exact (locald i k).2.2 ((slot_gate inc _ _ i z.property).mp t).2

theorem veto [Fintype (Pair inc)] (u v : W)
    (path : Relation.ReflTransGen (adjacent inc) u v)
    (z : Pair inc) (d : ∀ i, inc v i → symbol inc i z = diff) :
    ¬ locked (dynamics inc) (lamp inc u) z := by
  intro h
  have hv := across inc u v path z h
  let y := (dynamics inc).symm z
  have e : dynamics inc y = z := Equiv.apply_symm_apply _ _
  have hy : locked (dynamics inc) (lamp inc v) y := by
    obtain ⟨k,hk⟩ := hv
    refine ⟨k+1,fun n => ?_⟩
    rw [← add_assoc,Function.iterate_succ_apply,e]
    exact hk n
  obtain ⟨a,b,c⟩ := destroy inc v z d
  have oldLayer := congrArg (fun p : Pair inc => p.val.1) e
  change y.val.2 = z.val.1 at oldLayer
  apply incompatible (dynamics inc) (lamp inc v) y _ _ _ hy
  · unfold lamp
    rw [oldLayer]
    exact decide_eq_false a
  · rw [e]
    exact decide_eq_false b
  · rw [e]
    exact decide_eq_false c

-- Any valid pair of trits can be replaced by different, nonblank
-- bits by changing at most one trit. Such a change never adds a blank.
theorem local_edit (x y : Trit) (allowed : ¬(x = none ∧ y = none)) :
    ∃ a b : Bool, (some a = x ∨ some b = y) ∧
    encode (some a) (some b) = diff := by
  rcases x with _|(_|_) <;> rcases y with _|(_|_) <;> first | decide | contradiction

-- A one-slot perturbation on a path, written as a semi-infinite row.
-- The repeated right tail may be truncated after any positive length
-- while these equations hold: its last entry always has a copy of itself
-- as its unused neighbour. The truncated left end is treated likewise.
def rowStep (f : ℕ → Tag) (i : ℕ) : Tag :=
  update (f i) (decide (f (i-1) = now ∨ f i = now ∨ f (i+1) = now))

def row0 (m k i : ℕ) : Tag :=
  if i < k then old else if i = k then diff else if i < m then now
  else if i = m then diff else same

def row1 (m k i : ℕ) : Tag :=
  if i ≤ k then same else if i < m then old else if i = m then same else now

def row2 (m k i : ℕ) : Tag :=
  if i ≤ k then now else if i < m then same else if i = m then diff else old

theorem front0 (m k : ℕ) (h : k+1 < m) : rowStep (row0 m k) = row1 m k := by
  funext i
  simp only [rowStep,row0,row1]
  split_ifs <;> first | rfl | omega

theorem front1 (m k : ℕ) (h : k+1 < m) : rowStep (row1 m k) = row2 m k := by
  funext i
  simp only [rowStep,row1,row2]
  split_ifs <;> first | rfl | omega

theorem front2 (m k : ℕ) (h : k+1 < m) : rowStep (row2 m k) = row0 m (k+1) := by
  funext i
  simp only [rowStep,row2,row0]
  split_ifs <;> first | rfl | omega

theorem flight (m k : ℕ) (h : k < m) : rowStep^[3*k] (row0 m 0) = row0 m k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,add_comm,Function.iterate_add_apply,ih (by omega)]
    change rowStep (rowStep (rowStep (row0 m k))) = _
    rw [front0 m k h,front1 m k h,front2 m k h]

def readPair (m : ℕ) (x : ℕ → Tag) : Bool × Bool :=
  (decide (x (m-1) = now ∨ x m = now), decide (x m = now ∨ x (m+1) = now))

theorem before (m k : ℕ) (h : k+1 < m) :
    readPair m (row0 m k) = (true,false) ∧ readPair m (row1 m k) = (false,true) ∧
    readPair m (row2 m k) = (false,false) := by
  refine ⟨?_,?_,?_⟩
  · simp only [readPair,row0]
    split_ifs <;> first | rfl | omega
  · simp only [readPair,row1]
    split_ifs <;> first | rfl | omega
  · simp only [readPair,row2]
    split_ifs <;> first | rfl | omega

theorem arrival (m : ℕ) (h : 1 ≤ m) :
    readPair m (rowStep^[3*(m-1)] (row0 m 0)) = (false,false) := by
  rw [flight m _ (by omega)]
  simp only [readPair,row0]
  split_ifs <;> first | rfl | omega

end
end DeepThought.PulseRigidity
