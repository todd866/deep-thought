import ForwardClock
namespace DeepThought.ClockCompletion
open DeepThought.ForwardClock

variable {I A : Type}
abbrev Bank (I A : Type) := Signal (I → A)
def sync (x y : Bank I A) (i : I) := ∀ t, x t i = y t i
def close (x y : Bank I A) := ∀ L : List I, ∃ n, ∀ i ∈ L, sync y (shift n x) i
def cycles (p : I → Nat) (x : Bank I A) := ∀ i t, x (t+p i) i = x t i
def mid (p : I → Nat) (x : Bank I A) : Bank I A := fun t i => x (t+(p i/2+1)) i

-- Locality is relative to the orbit closure. The witness list can
-- depend on both the input and the requested output coordinate.
def root (x : Bank I A) (F : Bank I A → Bank I A) :=
  (∀ y, close x y → close x (F y)) ∧
  (∀ y, close x y → ∀ i, ∃ L : List I, ∀ z, close x z →
    (∀ j ∈ L, sync y z j) → sync (F y) (F z) i) ∧
  ∀ y, close x y → F (F y) = shift 1 y

private theorem live (x : Bank I A) (n : Nat) : close x (shift n x) :=
  fun _ => ⟨n,fun _ _ _ => rfl⟩

theorem inherited {p : I → Nat} {x y : Bank I A} (h : cycles p x)
    (a : close x y) : cycles p y := by
  intro i t
  obtain ⟨n,e⟩ := a [i]
  have b := e i (by simp)
  rw [b,b t]
  unfold shift
  rw [show t+p i+n=t+n+p i by omega,h i]

-- If two applications of n ticks look like one, n agrees with
-- the canonical half-shift on that entire channel.
private theorem cancel {x : Bank I A} (i : I) (p n : Nat) (odd : p%2=1)
    (cycle : ∀ t, x (t+p) i=x t i)
    (twice : ∀ t, x (t+(n+n)) i=x (t+1) i) :
    ∀ t, x (t+n) i=x (t+(p/2+1)) i := by
  have repeatStep (k t : Nat) : x (t+k*(n+n)) i=x (t+k) i := by
    induction k generalizing t with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul,← Nat.add_assoc,twice,show t+k*(n+n)+1=t+1+k*(n+n) by omega,
        ih,show t+1+k=t+k.succ by omega]
  have many (k t : Nat) : x (t+k*p) i=x t i := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul,← Nat.add_assoc,cycle,ih]
  intro t
  have eq : (p/2+1)*(n+n)=n+n*p := by
    rw [← Nat.mul_two, Nat.mul_comm n 2,← Nat.mul_assoc,
        show (p/2+1)*2=p+1 by omega,Nat.mul_comm (p+1),Nat.mul_succ,Nat.add_comm]
  rw [← repeatStep (p/2+1) t,eq,← Nat.add_assoc,many]

theorem common (p : I → Nat) (odd : ∀ i, p i%2=1) (L : List I) :
    ∃ P : Nat, P%2=1 ∧ ∀ i ∈ L, p i ∣ P := by
  induction L with
  | nil => exact ⟨1,rfl,by simp⟩
  | cons j L ih =>
    obtain ⟨P,o,h⟩ := ih
    refine ⟨p j * P,by rw [Nat.mul_mod,odd j,o],?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl|a
    · exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (h i a) (Nat.dvd_mul_left _ _)

theorem finite (p : I → Nat) (odd : ∀ i, p i%2=1) {x : Bank I A} (h : cycles p x)
    (L : List I) : ∃ n, ∀ i ∈ L, sync (mid p x) (shift n x) i := by
  obtain ⟨P,o,div⟩ := common p odd L
  refine ⟨P/2+1,?_⟩
  intro i hi t
  apply Eq.symm
  apply cancel i (p i) (P/2+1) (odd i) (h i)
  intro u
  rw [show u+(P/2+1+(P/2+1))=u+1+P by omega]
  obtain ⟨k,e⟩ := div i hi
  rw [e]
  clear e
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ,← Nat.add_assoc,h i,ih]

theorem existsMid (p : I → Nat) (odd : ∀ i, p i%2=1) {x : Bank I A} (h : cycles p x) :
    root x (mid p) := by
  refine ⟨?_,?_,?_⟩
  · intro y hy L
    obtain ⟨n,e⟩ := finite p odd (inherited h hy) L
    obtain ⟨m,a⟩ := hy L
    refine ⟨n+m,?_⟩
    intro i hi t
    exact (e i hi t).trans ((a i hi (t+n)).trans (by unfold shift; rw [Nat.add_assoc]))
  · intro y _ i
    exact ⟨[i],fun z _ agree t => agree i (by simp) _⟩
  · intro y hy
    funext t i
    unfold mid shift
    have := odd i
    rw [show t+(p i/2+1)+(p i/2+1)=t+1+p i by omega,inherited h hy i]

private theorem commute {x : Bank I A} {F : Bank I A → Bank I A} (a : root x F)
    (n : Nat) : F (shift n x) = shift n (F x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have step (y : Bank I A) : shift (n+1) y = shift 1 (shift n y) := by
      funext t; unfold shift; rw [show t+(n+1)=t+1+n by omega]
    rw [step,← a.2.2 _ (live x n),a.2.2 _ (a.1 _ (live x n)),ih,step (F x)]

theorem unique (p : I → Nat) (odd : ∀ i, p i%2=1) {x : Bank I A} (h : cycles p x)
    {F : Bank I A → Bank I A} (a : root x F) {y} (hy : close x y) :
    F y = mid p y := by
  have init : close x x := live x 0
  have start : F x = mid p x := by
    funext t i
    obtain ⟨L,loc⟩ := a.2.1 _ (a.1 _ init) i
    obtain ⟨n,e⟩ := a.1 _ init (i::L)
    have atI := e i (by simp)
    have s := loc _ (live x n) (fun j hj => e j (by simp [hj]))
    rw [a.2.2 _ init,commute a] at s
    refine (atI t).trans (cancel i (p i) n (odd i) (h i) ?_ t)
    intro u
    rw [← Nat.add_assoc]
    exact (atI (u+n)).symm.trans (s u).symm
  funext t i
  obtain ⟨L,loc⟩ := a.2.1 _ hy i
  obtain ⟨n,e⟩ := hy (i::L)
  have s := loc _ (live x n) (fun j hj => e j (by simp [hj]))
  rw [commute a,start] at s
  refine (s t).trans ?_
  unfold shift mid
  rw [e i (by simp)]
  unfold shift
  rw [show t+n+(p i/2+1)=t+(p i/2+1)+n by omega]

-- Under odd channel periods, a raw orbit root is equivalent to an
-- actual common positive period, even when the index type is infinite.
theorem raw (p : I → Nat) (odd : ∀ i, p i%2=1) {x : Bank I A} (h : cycles p x) :
    half x ↔ ∃ P, 0 < P ∧ periodic x P := by
  constructor
  · intro rootX
    obtain ⟨n,e⟩ := (criterion _).mp rootX
    by_cases z : n=0
    · subst n; exact ⟨1,by decide,fun t => (congrFun e t).symm⟩
    refine ⟨n+n-1,by omega,?_⟩
    intro t
    funext i
    have a := congrFun (congrFun e (t+p i-1)) i
    unfold shift at a
    have := odd i
    rw [show t+p i-1+(n+n)=t+(n+n-1)+p i by omega,
        show t+p i-1+1=t+p i by omega,h i,h i] at a
    exact a
  · rintro ⟨P,pos,cycle⟩
    suffices aux : ∀ m, 0 < m → periodic x m → half x from aux P pos cycle
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm a
      rcases Nat.mod_two_eq_zero_or_one m with even|o
      · apply ih (m/2) (by omega) (by omega)
        intro t
        funext i
        have many (j u : Nat) : x (u+j*m) i=x u i := by
          induction j with
          | zero => simp
          | succ j ij =>
            rw [Nat.succ_mul,← Nat.add_assoc,a,ij]
        have localCycle (j : Nat) : x (t+j*p i) i=x t i := by
          induction j with
          | zero => simp
          | succ j ij => rw [Nat.succ_mul,← Nat.add_assoc,h i,ij]
        have o := odd i
        have eq : m/2+(p i/2)*m = m/2*p i := by
          have e := Nat.mul_add (m/2) (p i/2*2) 1
          rw [show p i/2*2+1=p i by omega,Nat.mul_one,Nat.mul_left_comm,
            show m/2*2=m by omega] at e
          omega
        rw [← many (p i/2) (t+m/2),Nat.add_assoc,eq,localCycle]
      · exact (oddPart 0 o (by simpa using a : periodic x (m*2^0))).mpr a

def dial (i : Nat) := 2*i+1
def bank : Bank Nat Nat := fun t i => t % dial i

theorem separation : ¬ half bank ∧ root bank (mid dial) ∧
    (∀ F, root bank F → ∀ y, close bank y → F y = mid dial y) ∧
    (∀ L : List Nat, ∃ n, ∀ i ∈ L, sync (mid dial bank) (shift n bank) i) ∧
    ∀ n, mid dial bank ≠ shift n bank := by
  have o : ∀ i, dial i%2=1 := by intro i; unfold dial; omega
  have c : cycles dial bank := fun i t => Nat.add_mod_right t (dial i)
  refine ⟨?_,existsMid dial o c,fun _ a _ b => unique dial o c a b,finite dial o c,?_⟩
  · intro r
    obtain ⟨P,hP,e⟩ := (raw dial o c).mp r
    have a := congrFun (e 0) P
    unfold bank dial at a
    rw [Nat.mod_eq_of_lt (by omega : 0+P < 2*P+1),Nat.zero_mod] at a
    omega
  · intro n e
    have a := congrFun (congrFun e 0) (n+1)
    unfold mid shift bank dial at a
    rw [Nat.mod_eq_of_lt (by omega : 0+((2*(n+1)+1)/2+1)<2*(n+1)+1),
        Nat.mod_eq_of_lt (by omega : 0+n<2*(n+1)+1)] at a
    omega
end DeepThought.ClockCompletion
