import WireLag
import WireDivisor

/-! Lift the prefix equation to physical change records. A pair that
still agrees one read before recovery must first show a full row at n.
The order of the pair below puts the final vacancy first. -/
namespace DeepThought.WireLast
open WireClock WireEvents WireRecovery WireLag WireDivisor
open scoped Classical
noncomputable section

variable {N k n d : ℕ} {w v : Word} {a b : ℕ → ℕ}

def Agree (n k : ℕ) (w : Word) (a : ℕ → ℕ) (v : Word) (b : ℕ → ℕ) :=
  ∀ i ≤ n+n, view k w (a i) = view k v (b i)

structure Mark (n k : ℕ) (w : Word) : Prop where
  empty : w (n-1) = false
  full : Full (view k w n)

-- The sentinel at 0 is the last bit of the vacancy-ending candidate.
def line (n : ℕ) (w : Word) : Trace :=
  fun i => if i = 0 then false else if i ≤ n then w (i-1) else true

theorem marker (s : Size N k n) (p : Stream N k w a) (q : Stream N k v b)
    (e : Agree n k w a v b) (ne : w ≠ v) : Mark n k w ∧ Mark n k v := by
  obtain ⟨len,le,hn⟩ := s
  have run (m : ℕ) (ml : m ≤ n+1) (none : ∀ i < m, ¬ Full (view k w (a i))) :
      a m = m ∧ b m = m := by
    refine ⟨contiguous p (by omega) m none,contiguous q (by omega) m ?_⟩
    intro i lt
    rw [← e i (by omega)]
    exact none i lt
  by_cases hit : ∃ i, i ≤ n ∧ Full (view k w (a i))
  · let m := Nat.find hit
    obtain ⟨ml,h⟩ : m ≤ n ∧ Full (view k w (a m)) := Nat.find_spec hit
    have g : Full (view k v (b m)) := by rw [← e m (by omega)]; exact h
    have start := run m (by omega) (fun i lt full => Nat.find_min hit lt ⟨by omega,full⟩)
    by_cases late : m = n
    · have prior := before_full p (by omega) h
      have other := before_full q (by omega) g
      rw [start.1,late,show n+(N+N)-1 = n-1+(N+N) by omega,p.live.cycle] at prior
      rw [start.2,late,show n+(N+N)-1 = n-1+(N+N) by omega,q.live.cycle] at other
      rw [start.1,late] at h
      rw [start.2,late] at g
      exact ⟨⟨prior,h⟩,⟨other,g⟩⟩
    exfalso
    apply ne
    apply align p q (by omega) (by omega) (start.1.trans start.2.symm) h g
    apply cover (k:=k) (moved p.live _) (moved q.live _) (L:=n+1) (by omega) (by omega)
    · rw [departure p (by omega) h 0 (by omega),departure q (by omega) g 0 (by omega)]
      exact e _ (by omega)
    · rw [departure p (by omega) h (n+1) (by omega),departure q (by omega) g (n+1) (by omega)]
      exact e _ (by omega)
  · have origin := run (n+1) le_rfl (fun i lt full => hit ⟨i,by omega,full⟩)
    exfalso
    apply ne
    apply cover (k:=k) p.live q.live (L:=n+1) (by omega) (by omega)
    · simpa only [p.first,q.first] using e 0 (by omega)
    · simpa only [origin.1,origin.2] using e (n+1) (by omega)

theorem sync (s : Size N k n) (p : Stream N k w a) (h : Mark n k w)
    {i : ℕ} (le : i ≤ n) : a i = i := by
  have := s.width
  induction i with
  | zero => exact p.first
  | succ i ih =>
    have r := ih (by omega)
    have empty : ¬ Full (view k w (a i)) := by
      intro full
      have f := full ⟨n-1-i,by omega⟩
      simp only [view,r,show i+(n-1-i) = n-1 by omega,h.empty] at f
      contradiction
    rw [unit_step p (wide s) empty,r]

theorem at_mark (s : Size N k n) (p : Stream N k w a) (h : Mark n k w) :
    Full (view k w (a n)) := by rw [sync s p h le_rfl]; exact h.full

theorem middle (h : Mark n k w) {i : ℕ} (lo : n ≤ i) (hi : i < n+k) :
    w i = true := by
  have f := h.full ⟨i-n,by omega⟩
  simpa only [view,Nat.add_sub_of_le lo] using f

theorem common (s : Size N k n) (p : Stream N k w a) (q : Stream N k v b)
    (e : Agree n k w a v b) : line n w = line n v := by
  have r := e 0 (by omega)
  have := s.width
  rw [p.first,q.first] at r
  funext i
  unfold line
  split
  · rfl
  split
  · simpa only [view,Nat.zero_add] using congrFun r ⟨i-1,by omega⟩
  · rfl

theorem equal_before (h : Mark n k w) (g : Mark n k v) (r : line n w = line n v)
    {t : ℕ} (hi : t < n+k) : w t = v t := by
  by_cases lt : t < n
  · simpa [line,show t+1 ≤ n by omega] using congrFun r (t+1)
  rw [middle h (by omega) hi,middle g (by omega) hi]

theorem differs (s : Size N k n) (p : Stream N k w a) (q : Stream N k v b)
    (e : Agree n k w a v b) (ne : w ≠ v) : w (n+k) ≠ v (n+k) := by
  obtain ⟨h,g⟩ := marker s p q e ne
  intro eq
  apply ne
  have := s.cycle
  funext t
  rw [WireClock.reduce p.live.cycle t,WireClock.reduce q.live.cycle t]
  have := Nat.mod_lt t (by omega : 0 < N+N)
  by_cases endbit : t%(N+N) = n+k
  · rw [endbit,eq]
  exact equal_before h g (common s p q e) (by omega)

-- The incoming tail from the last raw bit wraps into the initial prefix.
theorem wrap (s : Size N k n) (p : Stream N k w a) (h : Mark n k w)
    {t : ℕ} (pos : 0 < t) (hi : t ≤ n+n) : w (n+k+t) = line n w t := by
  have := s.cycle
  have := s.width
  rw [show n+k+t = t-1+(N+N) by omega,p.live.cycle]
  simp only [line,ite_eq_right pos.ne']
  split
  · rfl
  exact middle h (by omega) (by omega)

theorem wait_spec (s : Size N k n) (p : Stream N k w a) (h : Mark n k w) :
    w (n+k+wait a n) = false ∧ ∀ i < wait a n, w (n+k+i) = true := by
  have f := at_mark s p h
  have l : last a n = n + wait a n := by rw [finish p,sync s p h le_rfl]
  constructor
  · rw [show n+k+wait a n = last a n+k by omega]
    exact after_full p f
  · intro i lt
    exact during p f (by rw [sync s p h le_rfl]; omega) (by omega)

theorem wait_eq (s : Size N k n) (p : Stream N k w a) (h : Mark n k w)
    (endbit : w (n+k) = false) : wait a n = 0 := by
  by_contra! ne
  have one := (wait_spec s p h).2 0 (by omega)
  rw [Nat.add_zero,endbit] at one
  contradiction

theorem first_zero (s : Size N k n) (p : Stream N k w a) (h : Mark n k w)
    (endbit : w (n+k) = true) :
    0 < wait a n ∧ wait a n ≤ n ∧ line n w (wait a n) = false ∧
    ∀ i, 0 < i → i < wait a n → line n w i = true := by
  have spec := wait_spec s p h
  have le := bound s p (at_mark s p h)
  have pos : 0 < wait a n := by
    by_contra! bad
    have z := spec.1
    rw [show wait a n = 0 by omega,Nat.add_zero,endbit] at z
    contradiction
  refine ⟨pos,le,(wrap s p h pos (by omega)).symm.trans spec.1,?_⟩
  intro i lt hi
  rw [← wrap s p h lt (by omega)]
  exact spec.2 i hi

theorem post (s : Size N k n) (p : Stream N k w a) (h : Mark n k w)
    {j : ℕ} (lo : 0 < j) (hi : j ≤ n) :
    a (n+j) = n + wait a n + j := by
  have := s.width
  rw [following p (wide s) (at_mark s p h) j lo (by omega),finish p,sync s p h le_rfl]

theorem forward (s : Size N k n) (p : Stream N k w a) (q : Stream N k v b)
    (e : Agree n k w a v b) (z : w (n+k) = false) (o : v (n+k) = true) :
    wait a n = 0 ∧ Match n (wait b n) (line n w) := by
  have ne : w ≠ v := by intro eq; rw [eq,o] at z; contradiction
  obtain ⟨h,g⟩ := marker s p q e ne
  obtain ⟨pos,le,_,first⟩ := first_zero s q g o
  have zero := wait_eq s p h z
  have same := common s p q e
  have hn := s.pos
  have := s.width
  refine ⟨zero,pos,le,by simp [line],?_,?_,?_,?_⟩
  · rw [same]
    exact first
  · simp [line,hn.ne',h.empty]
  · intro i hi
    simp [line,show i ≠ 0 by omega,show ¬ i ≤ n by omega]
  · intro t lt
    have eq := e (n+n) le_rfl
    rw [post s p h hn le_rfl,post s q g hn le_rfl,zero] at eq
    have f := congrFun eq ⟨k-n+t,by omega⟩
    simp only [view] at f
    rw [show n+0+n+(k-n+t) = n+k+t by omega,
        show n+wait b n+n+(k-n+t) = n+k+(t+wait b n) by omega,
        wrap s q g (by omega) (by omega),← same] at f
    by_cases t0 : t = 0
    · subst t
      simpa [z,line] using f
    rw [← wrap s p h (by omega : 0 < t) (by omega)]
    exact f

-- Build the same record from a matching prefix. No launch state or
-- waiting time is supplied to the reader.
theorem backward (s : Size N k n) (p : Stream N k w a) (q : Stream N k v b)
    (h : Mark n k w) (g : Mark n k v) (same : line n w = line n v)
    (z : w (n+k) = false) (o : v (n+k) = true) (r : Match n d (line n w)) :
    Agree n k w a v b ∧ wait a n = 0 ∧ wait b n = d := by
  have zero := wait_eq s p h z
  obtain ⟨pos,le,stop,first⟩ := first_zero s q g o
  have delay : wait b n = d := by
    rw [← same] at stop first
    rcases lt_trichotomy (wait b n) d with lt|eq|gt
    · rw [r.first _ pos lt] at stop
      contradiction
    · exact eq
    have u := first d r.pos gt
    rw [(zeros r d r.le).mpr (dvd_refl d)] at u
    contradiction
  have := s.width
  refine ⟨?_,zero,delay⟩
  intro i upto
  by_cases early : i ≤ n
  · rw [sync s p h early,sync s q g early]
    funext j
    exact equal_before h g same (t:=i+j.val) (by omega)
  let u := i-n
  have near : 0 < u := by unfold u; omega
  have hi : u ≤ n := by unfold u; omega
  rw [show i = n+u by unfold u; omega,post s p h near hi,post s q g near hi,zero,delay]
  funext j
  unfold view
  by_cases pre : u+j.val < k
  · rw [middle h (by omega) (by omega)]
    symm
    apply during q (at_mark s q g)
    · rw [sync s q g le_rfl]; omega
    · rw [finish q,sync s q g le_rfl,delay]; omega
  let t := u+j.val-k
  have lt : t < n := by unfold t; omega
  have a0 : w (n+k+t) = line n w t := by
    by_cases eq : t = 0
    · simp [eq,z,line]
    exact wrap s p h (by omega) (by omega)
  rw [show n+0+u+j.val = n+k+t by unfold t; omega,
      show n+d+u+j.val = n+k+(t+d) by unfold t; omega,a0,
      wrap s q g (by omega) (by omega),← same,r.agree t lt]

-- Realise every arithmetic solution, in both possible final-bit states.
def build (n k : ℕ) (x : Trace) (u : Bool) : Word := fun t =>
  let i := t%(n+k+1)
  if i = n+k then u else x (i+1)

theorem point {x : Trace} {u : Bool} {t : ℕ} (lt : t < n+k) :
    build n k x u t = x (t+1) := by
  simp [build,Nat.mod_eq_of_lt (by omega : t < n+k+1),lt.ne]

theorem endpoint (n k : ℕ) (x : Trace) (u : Bool) :
    build n k x u (n+k) = u := by
  simp [build,Nat.mod_eq_of_lt (by omega : n+k < n+k+1)]

theorem realise (s : Size N k n) {x : Trace} (r : Match n d x) (u : Bool) :
    Mark n k (build n k x u) ∧ line n (build n k x u) = x ∧
    ∃ a, Stream N k (build n k x u) a := by
  obtain ⟨len,le,hn⟩ := s
  have h : Mark n k (build n k x u) := by
    constructor
    · rw [point (by omega),show n-1+1 = n by omega,r.final]
    · intro i
      unfold view
      rw [point (by omega),r.beyond _ (by omega)]
  have live : Live N (build n k x u) := by
    refine ⟨first_lap (by omega) ?_ ?_,⟨n-1,h.empty⟩⟩
    · intro t
      simp only [build,← len,Nat.add_mod_right]
    · intro t lt zero
      have small : t < n := by
        by_contra! bad
        rw [middle h bad (by omega)] at zero
        contradiction
      exact middle h (by omega) (by omega)
  refine ⟨h,?_,exists_stream live (by omega) ?_⟩
  · funext i
    by_cases z : i = 0
    · simp [z,line,r.initial]
    by_cases small : i ≤ n
    · simp only [line,ite_eq_right z,ite_eq_left small]
      rw [point (by omega),show i-1+1 = i by omega]
    simp [line,z,small,r.beyond i (by omega)]
  · intro eq
    have both : view k (build n k x u) 0 = view k (build n k x u) (N+N) := by
      funext i
      unfold view
      rw [Nat.zero_add,Nat.add_comm,live.cycle]
    have full := silent_full live (by omega : N ≤ k)
      (show view k (build n k x u) (N+N-1) = view k (build n k x u) (N+N-1+1) by
        rw [show N+N-1+1 = N+N by omega,eq,both])
    rw [eq] at full
    have f := full ⟨n-1,by omega⟩
    simp only [view,Nat.zero_add,h.empty] at f
    contradiction

theorem rebuild (s : Size N k n) (p : Stream N k w a) (h : Mark n k w) :
    build n k (line n w) (w (n+k)) = w := by
  funext t
  conv_rhs => rw [WireClock.reduce p.live.cycle t,← s.cycle]
  have lt := Nat.mod_lt t (by omega : 0 < n+k+1)
  unfold build
  generalize t%(n+k+1) = i at lt ⊢
  dsimp only
  split
  · rename_i e
    rw [e]
  simp only [line,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
  split
  · rfl
  exact (middle h (by omega) (by omega)).symm

abbrev Record (n k : ℕ) := Fin (n+n+1) → Fin k → Bool
def record (n k : ℕ) (w : Word) (a : ℕ → ℕ) : Record n k :=
  fun i => view k w (a i.val)
def code (n k : ℕ) (x : Trace) : Record n k := record n k (build n k x false) id

theorem plain (s : Size N k n) (p : Stream N k w a) (h : Mark n k w)
    (z : w (n+k) = false) : record n k w a = code n k (line n w) := by
  have wrapword := rebuild s p h
  rw [z] at wrapword
  unfold code
  rw [wrapword]
  funext i
  have eq : a i.val = i.val := by
    by_cases small : i.val ≤ n
    · exact sync s p h small
    have q := post s p h (j:=i.val-n) (by omega) (by omega)
    rw [wait_eq s p h z,show n+(i.val-n) = i.val by omega] at q
    omega
  simp only [record,id,eq]

theorem identical : record n k w a = record n k v b ↔ Agree n k w a v b := by
  constructor
  · intro e i lt
    exact congrFun e ⟨i,by omega⟩
  · intro e
    funext i
    exact e i.val (by omega)

theorem twins (s : Size N k n) {x : Trace} (r : Match n d x) :
    ∃ a b, Stream N k (build n k x false) a ∧ Stream N k (build n k x true) b ∧
      record n k (build n k x false) a = code n k x ∧
      record n k (build n k x true) b = code n k x ∧ wait a n = 0 ∧ wait b n = d := by
  obtain ⟨h,hw,a,p⟩ := realise s r false
  obtain ⟨g,gv,b,q⟩ := realise s r true
  obtain ⟨same,zero,delay⟩ := backward s p q h g (hw.trans gv.symm)
    (endpoint _ _ _ _) (endpoint _ _ _ _) (by rw [hw]; exact r)
  have z := plain s p h (endpoint _ _ _ _)
  rw [hw] at z
  exact ⟨a,b,p,q,z,(identical.mpr same).symm.trans z,zero,delay⟩

def Ambiguous (N : ℕ) (R : Record n k) : Prop :=
  ∃ w v a b, Stream N k w a ∧ Stream N k v b ∧ w ≠ v ∧
    record n k w a = R ∧ record n k v b = R

def catalogue (n k : ℕ) := (prefixes n).image (code n k)

theorem listed (s : Size N k n) (p : Stream N k w a) (q : Stream N k v b)
    (e : Agree n k w a v b) (z : w (n+k) = false) (o : v (n+k) = true) :
    record n k w a ∈ catalogue n k := by
  have ne : w ≠ v := by intro eq; rw [eq,o] at z; contradiction
  have h := (marker s p q e ne).1
  have r := (forward s p q e z o).2
  exact Finset.mem_image.mpr
    ⟨line n w,(membership s.pos).mpr ⟨_,r⟩,(plain s p h z).symm⟩

theorem exact_catalogue (s : Size N k n) (R : Record n k) :
    Ambiguous N R ↔ R ∈ catalogue n k := by
  constructor
  · rintro ⟨w,v,a,b,p,q,ne,r,t⟩
    have e := identical.mp (r.trans t.symm)
    have endbit := differs s p q e ne
    cases z : w (n+k) with
    | false =>
      have o : v (n+k) = true := by cases f : v (n+k) <;> simp_all
      rw [← r]
      exact listed s p q e z o
    | true =>
      have o : v (n+k) = false := by cases f : v (n+k) <;> simp_all
      rw [← t]
      exact listed s q p (identical.mp (t.trans r.symm)) o z
  · intro mem
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp mem
    obtain ⟨d,r⟩ := (membership s.pos).mp hx
    obtain ⟨a,b,p,q,l,u,_,_⟩ := twins s r
    refine ⟨_,_,a,b,p,q,?_,l,u⟩
    intro eq
    have e := congrFun eq (n+k)
    rw [endpoint,endpoint] at e
    contradiction

theorem count_records (s : Size N k n) :
    (Finset.univ.filter (fun R : Record n k => Ambiguous N R)).card =
    n.divisors.card := by
  have cat : Finset.univ.filter (fun R : Record n k => Ambiguous N R) = catalogue n k := by
    ext R
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,exact_catalogue s]
  rw [cat,← WireDivisor.count s.pos]
  apply Finset.card_image_iff.mpr
  intro x hx y hy eq
  obtain ⟨d,r⟩ := (membership s.pos).mp hx
  obtain ⟨f,u⟩ := (membership s.pos).mp hy
  obtain ⟨a,_,p,_,l,_,_,_⟩ := twins s r
  obtain ⟨b,_,q,_,t,_,_,_⟩ := twins s u
  have same := common s p q (identical.mp (l.trans (eq.trans t.symm)))
  rw [(realise s r false).2.1,(realise s u false).2.1] at same
  exact same

-- One missing arrival prevents even recovery modulo two. The same
-- example works for every modulus greater than one.
theorem sharp_lag (s : Size N k n) :
    ∃ w v a b, Stream N k w a ∧ Stream N k v b ∧
      Agree n k w a v b ∧ a n = n ∧ b n = n ∧
      a (n+1) = n+1 ∧ b (n+1) = n+2 ∧ a (n+n)+1 = b (n+n) := by
  have r : Match n 1 (repeated n 1) := (classify s.pos).mpr ⟨one_dvd _,rfl⟩
  obtain ⟨a,b,p,q,l,t,zero,one⟩ := twins s r
  have h := (realise s r false).1
  have g := (realise s r true).1
  have i := sync s p h le_rfl
  have j := sync s q g le_rfl
  refine ⟨_,_,a,b,p,q,identical.mp (l.trans t.symm),i,j,?_,?_,?_⟩
  · rw [bridge p,i,zero,Nat.add_zero]
  · rw [bridge q,j,one]
  · rw [post s p h s.pos le_rfl,post s q g s.pos le_rfl,zero,one]
    omega

-- Even if a reader can use the entire prefix and is told the marker
-- index, a shorter delay cannot always recover the wait modulo M.
theorem early_impossible (s : Size N k n) {M : ℕ} (hm : 2 ≤ M)
    {j : ℕ} (early : j < n+1) :
    ¬ ∃ f : (Fin (n+j+1) → Fin k → Bool) → ℕ,
      ∀ w a, Stream N k w a → Full (view k w (a n)) →
        f (fun i => view k w (a i.val)) = wait a n % M := by
  rintro ⟨f,ok⟩
  have r : Match n 1 (repeated n 1) := (classify s.pos).mpr ⟨one_dvd _,rfl⟩
  obtain ⟨a,b,p,q,l,t,zero,one⟩ := twins s r
  have h := at_mark s p (realise s r false).1
  have g := at_mark s q (realise s r true).1
  have same := identical.mp (l.trans t.symm)
  have eq : (fun i : Fin (n+j+1) => view k (build n k (repeated n 1) false) (a i.val)) =
      (fun i => view k (build n k (repeated n 1) true) (b i.val)) :=
    funext (fun i => same i.val (by omega))
  have out := congrArg f eq
  rw [ok _ _ p h,ok _ _ q g,zero,one,Nat.zero_mod,Nat.mod_eq_of_lt (by omega : 1 < M)] at out
  contradiction

end
end DeepThought.WireLast
