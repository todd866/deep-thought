import WireLag

/-! A streaming reader. Its only state between arrivals is a Boolean.
The moving vacancy determines when to read the trailing ones. -/
namespace DeepThought.WireFlag
open WireClock WireEvents WireRecovery WireLag
open scoped Classical
noncomputable section

variable {N k n m i : ℕ} {w : Word} {a : ℕ → ℕ}

abbrev Row (k : ℕ) := Fin k → Bool

def ready (n : ℕ) (v : Row k) : Prop :=
  ∃ j : Fin k, j.val = k-(n+1) ∧ v j = false

def update (n : ℕ) (armed : Bool) (v : Row k) : Bool :=
  if Full v then true else if ready n v then false else armed

def report (n : ℕ) (armed : Bool) (v : Row k) : Option ℕ :=
  if armed = true ∧ ready n v then some (trailing v) else none

def flag (n : ℕ) (rows : ℕ → Row k) : ℕ → Bool
  | 0 => false
  | t+1 => update n (flag n rows t) (rows t)

def seen (k : ℕ) (w : Word) (a : ℕ → ℕ) (i : ℕ) := view k w (a i)

theorem hit (s : Size N k n) (p : Stream N k w a)
    (h : Full (seen k w a m)) (lt : m < i) (le : i ≤ m+(n+1)) :
    ¬ Full (seen k w a i) ∧ (ready n (seen k w a i) ↔ i = m+(n+1)) := by
  have := s.width
  have pos := s.pos
  let t := i-m
  have d : m+t = i := by unfold t; omega
  have f : Full (view k w (last a m)) := by
    rw [plateau p m (by rw [finish p]; omega) le_rfl]
    exact h
  have step : a i = last a m + t := by
    rw [← d]
    exact following p (wide s) h _ (by omega) (by omega)
  have z : seen k w a i ⟨k-t,by omega⟩ = false := by
    unfold seen view
    rw [step,show last a m+t+(k-t) = last a m+k by omega,after_full p h]
  constructor
  · intro full
    exact absurd (z.symm.trans (full _)) (by decide)
  constructor
  · rintro ⟨j,loc,zero⟩
    by_contra! early
    have one := f ⟨t+j.val,by omega⟩
    unfold seen view at zero
    rw [step,Nat.add_assoc] at zero
    exact absurd (zero.symm.trans one) (by decide)
  · intro now
    exact ⟨⟨k-t,by omega⟩,by dsimp; omega,z⟩

-- The invariant is stated before processing arrival i.
theorem armed_iff (s : Size N k n) (p : Stream N k w a) (i : ℕ) :
    flag n (seen k w a) i = true ↔
    ∃ m, Full (seen k w a m) ∧ m < i ∧ i ≤ m+(n+1) := by
  induction i with
  | zero => simp [flag]
  | succ i ih =>
    rw [flag]
    unfold update
    by_cases full : Full (seen k w a i)
    · rw [ite_eq_left full]
      exact iff_of_true rfl ⟨i,full,by omega,by omega⟩
    rw [ite_eq_right full]
    constructor
    · intro active
      split at active
      · contradiction
      rename_i later
      obtain ⟨m,h,lt,le⟩ := ih.mp active
      have ne := mt (hit s p h lt le).2.mpr later
      exact ⟨m,h,by omega,by omega⟩
    · rintro ⟨m,h,lt,le⟩
      have past : m < i := by
        by_contra! z
        rw [show m = i by omega] at h
        contradiction
      have r := hit s p h past (by omega)
      rw [ite_eq_right (mt r.2.mp (by omega))]
      exact ih.mpr ⟨m,h,past,by omega⟩

theorem exact_report (s : Size N k n) (p : Stream N k w a) (i d : ℕ) :
    report n (flag n (seen k w a) i) (seen k w a i) = some d ↔
      ∃ m, Full (seen k w a m) ∧ i = m+(n+1) ∧ wait a m = d := by
  unfold report
  constructor
  · intro out
    split at out
    · rename_i r
      obtain ⟨m,h,lt,le⟩ := (armed_iff s p i).mp r.1
      have due := (hit s p h lt le).2.mp r.2
      refine ⟨m,h,due,?_⟩
      rw [← read_wait s p h,← due]
      exact Option.some.inj out
    contradiction
  · rintro ⟨m,h,rfl,rfl⟩
    have f := (armed_iff s p (m+(n+1))).mpr ⟨m,h,by omega,le_rfl⟩
    have r := (hit s p h (i:=m+(n+1)) (by omega) le_rfl).2.mpr rfl
    rw [ite_eq_left (And.intro f r)]
    exact congrArg some (read_wait s p h)

-- At the same arrival index two streams have the same current row.
-- Only one has had a full-row event. An external arrival index therefore
-- cannot replace the flag, even if the reader is given that index for free.
theorem collision (s : Size N k n) :
    ∃ w v a b, Stream N k w a ∧ Stream N k v b ∧
      Full (seen k w a 0) ∧ ¬ Full (seen k v b 0) ∧
      seen k w a (n+1) = seen k v b (n+1) := by
  have len := s.cycle
  have lt := s.width
  have hn := s.pos
  have wideK := wide s
  let u : Word := fun t => decide (t%(N+N) ≠ n+k)
  have bit (t : ℕ) (hi : t < N+N) : u t = decide (t ≠ n+k) := by
    simp [u,Nat.mod_eq_of_lt hi]
  have zero : u (n+k) = false := by simp [bit _ (by omega : n+k < N+N)]
  have full : Full (view k u 0) := by
    intro j
    unfold view
    rw [Nat.zero_add,bit _ (by omega)]
    exact decide_eq_true (by omega)
  have hu : Live N u := by
    refine ⟨first_lap (by omega) ?_ ?_,⟨_,zero⟩⟩
    · intro t; simp [u]
    · intro t hi e
      rw [bit t (by omega)] at e
      simp [show t ≠ n+k by omega] at e
  have start : view k u (N+N-1) ≠ view k u 0 := by
    intro eq
    have e := (congrFun eq ⟨0,by omega⟩).trans (full _)
    simp [view,show N+N-1 = n+k by omega,zero] at e
  obtain ⟨a,p⟩ := exists_stream hu (by omega : 0 < k) start
  have h : Full (seen k u a 0) := by rw [seen,p.first]; exact full
  have d : last a 0 = n := by
    have l := bound s p h
    have top := finish p 0
    rw [p.first] at top
    have eq := after_full p h
    rw [bit _ (by omega)] at eq
    simp at eq
    omega
  have step : a (n+1) = n+(n+1) := by
    have f := following p (wide s) h (n+1) (by omega) (by omega)
    rwa [d,Nat.zero_add] at f
  let c := if N = k then 1 else 0
  have hc : c < n+1 ∧ c < N ∧ c+N ≠ k := by unfold c; split <;> omega
  let v : Word := fun t => decide (t%(N+N) ≠ c ∧ t%(N+N) ≠ k)
  have val (t : ℕ) (hi : t < N+N) : v t = decide (t ≠ c ∧ t ≠ k) := by
    simp [v,Nat.mod_eq_of_lt hi]
  have zc : v c = false := by simp [val c (by omega)]
  have zk : v k = false := by simp [val k (by omega)]
  have hv : Live N v := by
    refine ⟨first_lap (by omega) ?_ ?_,⟨_,zk⟩⟩
    · intro t; simp [v]
    · intro t hi e
      have eq : t = c := by
        by_contra! bad
        rw [val t (by omega)] at e
        simp [bad,show t ≠ k by omega] at e
      rw [val _ (by omega)]
      exact decide_eq_true (by omega)
  have notfull (i : ℕ) (small : i ≤ n+1) : ¬ Full (view k v i) := by
    intro f
    by_cases z : i = 0
    · subst i
      have e := f ⟨c,by omega⟩
      simp [view,zc] at e
    have e := f ⟨k-i,by omega⟩
    simp [view,show i+(k-i) = k by omega,zk] at e
  have fresh : view k v (N+N-1) ≠ view k v 0 := by
    intro eq
    apply notfull 0 (by omega)
    rw [← eq]
    apply silent_full hv wideK
    rw [show N+N-1+1 = N+N by omega,eq]
    funext j
    unfold view
    rw [Nat.zero_add,Nat.add_comm,hv.cycle]
  obtain ⟨b,q⟩ := exists_stream hv (by omega : 0 < k) fresh
  have consecutive (i : ℕ) (hi : i ≤ n+1) : b i = i := by
    induction i with
    | zero => exact q.first
    | succ i ih =>
      have prev := ih (by omega)
      have no : ¬ Full (view k v (b i)) := by rw [prev]; exact notfull _ (by omega)
      rw [unit_step q wideK no,prev]
  refine ⟨u,v,a,b,p,q,h,?_,?_⟩
  · rw [seen,q.first]
    exact notfull _ (by omega)
  · funext j
    unfold seen view
    rw [step,consecutive _ le_rfl,val _ (by omega)]
    by_cases small : n+(n+1)+j.val < N+N
    · rw [bit _ small]
      by_cases eq : n+1+j.val = k
      · simp [eq,show n+(n+1)+j.val = n+k by omega]
      simp [eq,show n+1+j.val ≠ c by omega,show n+(n+1)+j.val ≠ n+k by omega]
    let t := n+(n+1)+j.val-(N+N)
    rw [show n+(n+1)+j.val = t+(N+N) by unfold t; omega,hu.cycle,bit t (by unfold t; omega)]
    have smallt : t < n+k := by unfold t; omega
    simp [smallt.ne,show n+1+j.val ≠ c by omega,show n+1+j.val ≠ k by omega]

theorem no_stateless (s : Size N k n) :
    ¬ ∃ f : ℕ → Row k → Option ℕ, ∀ w a, Stream N k w a → ∀ i d,
      f i (seen k w a i) = some d ↔
        ∃ m, Full (seen k w a m) ∧ i = m+(n+1) ∧ wait a m = d := by
  rintro ⟨f,works⟩
  obtain ⟨u,v,a,b,p,q,h,g,same⟩ := collision s
  have r := (works u a p (n+1) (wait a 0)).mpr ⟨0,h,by omega,rfl⟩
  rw [same] at r
  obtain ⟨m,full,due,_⟩ := (works v b q _ _).mp r
  rw [show m = 0 by omega] at full
  exact g full

end
end DeepThought.WireFlag
