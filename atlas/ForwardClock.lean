import Std
namespace DeepThought.ForwardClock
variable {A : Type}
abbrev Signal (A : Type) := Nat → A
def shift (n : Nat) (x : Signal A) : Signal A := fun i => x (i+n)
def periodic (x : Signal A) (p : Nat) := ∀ i, x (i+p) = x i
def half (x : Signal A) := ∃ F : Signal A → Signal A,
  (∀ n, ∃ m, F (shift n x) = shift m x) ∧
  ∀ n, F (F (shift n x)) = shift (n+1) x

-- A half-step must act as a fixed phase translation on the orbit.
theorem criterion (x : Signal A) :
    half x ↔ ∃ m, shift (m+m) x = shift 1 x := by
  constructor
  · rintro ⟨F,keep,sq⟩
    obtain ⟨m,h⟩ := keep 0
    have move (n) : F (shift n x) = shift (m+n) x := by
      induction n with
      | zero => exact h
      | succ n ih =>
        rw [← sq n,ih,sq,Nat.add_assoc]
    exact ⟨m,(move m).symm.trans ((congrArg F h.symm).trans (sq 0))⟩
  · rintro ⟨m,h⟩
    refine ⟨shift m,fun n => ⟨m+n,?_⟩,fun n => ?_⟩
    · funext i; exact congrArg x (Nat.add_assoc i m n)
    · funext i
      have e := congrFun h (i+n)
      unfold shift at *
      rw [show i+m+m+n=i+n+(m+m) by omega, e,Nat.add_assoc]

private theorem times {x : Signal A} {p : Nat} (h : periodic x p) (i j : Nat) :
    x (i+j*p) = x i := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.succ_mul,← Nat.add_assoc,h,ih]

private theorem residue {x : Signal A} {p : Nat} (h : periodic x p) (i : Nat) :
    x (i%p) = x i := by
  have e := times h (i%p) (i/p)
  rw [Nat.mul_comm,Nat.mod_add_div] at e
  exact e.symm

private theorem oddRoot {x : Signal A} {p : Nat} (h : periodic x p) (odd : p%2=1) :
    half x := by
  refine (criterion _).mpr ⟨p/2+1,?_⟩
  funext i
  unfold shift
  rw [show i+(p/2+1+(p/2+1))=i+1+p by omega,h]

private theorem halve {x : Signal A} {d : Nat} (h : periodic x (d*2)) (root : half x) :
    periodic x d := by
  obtain ⟨m,e⟩ := (criterion _).mp root
  have repeatStep (n i : Nat) : x (i+n*(m+m)) = x (i+n) := by
    induction n generalizing i with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_mul,← Nat.add_assoc]
      have b := congrFun e (i+n*(m+m))
      unfold shift at b
      rw [b,show i+n*(m+m)+1=i+1+n*(m+m) by omega,ih]
      congr 1; omega
  intro i
  rw [← repeatStep d i,show d*(m+m)=m*(d*2) by
    rw [← Nat.mul_two,← Nat.mul_assoc,Nat.mul_comm d m,Nat.mul_assoc],times h]

theorem oddPart {x : Signal A} {d : Nat} (k : Nat) (odd : d%2=1)
    (h : periodic x (d*2^k)) : half x ↔ periodic x d := by
  refine ⟨fun root => ?_,fun a => oddRoot a odd⟩
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [Nat.pow_succ,← Nat.mul_assoc] at h
    exact ih (halve h root)

def valid (p : Nat) (x : Signal A) := periodic x p ∨ periodic x (p+1)

def first (n : Nat) (x y : Signal A) := ∀ i < n, x i = y i

-- Quantifiers enforce information flow. Only the first p-2 samples
-- choose the next two sites. Only those p readings choose the last.
def forward (A : Type) (p : Nat) :=
  ∀ z : Signal A, ∃ a, p-2 ≤ a ∧ a ≤ p-1 ∧ ∀ b c : A,
    ∃ j, a+1 < j ∧ j < 2*p ∧
      ∀ x y : Signal A, valid p x → valid p y →
        first (p-2) x z → first (p-2) y z →
        x a = b → y a = b → x (a+1) = c → y (a+1) = c →
        x j = y j → (half x ↔ half y)

private theorem complete {x y : Signal A} {n : Nat} (hn : 0 < n)
    (a : periodic x n) (b : periodic y n) (e : first n x y) : x = y := by
  funext i
  exact (residue a i).symm.trans ((e _ (Nat.mod_lt i hn)).trans (residue b i))

private theorem edge {x : Signal A} {n : Nat}
    (h : ¬ ∀ i < n, x i = x 0) : ∃ i, i+1 < n ∧ x i ≠ x (i+1) := by
  apply Classical.byContradiction; intro bad
  apply h; intro i hi
  induction i with
  | zero => rfl
  | succ i ih =>
    have e : x i = x (i+1) := Classical.byContradiction (fun ne => bad ⟨i,hi,ne⟩)
    exact e.symm.trans (ih (by omega))

private theorem changeTest {p d k i : Nat} {x : Signal A} (op : p%2=1)
    (od : d%2=1) (size : p+1=d*2^k) (hx : valid p x) (bad : ¬ periodic x d)
    (change : x i ≠ x (i+1)) : half x ↔ x (i+1+p) = x (i+1) := by
  rcases hx with a|a
  · exact iff_of_true (oddRoot a op) (a _)
  · rw [show i+1+p=i+(p+1) by omega,a]
    exact iff_of_false (fun h => bad ((oddPart k od (by rw [← size]; exact a :
      periodic x (d*2^k))).mp h)) change

private theorem endpoint {p d : Nat} {x : Signal A}
    (od : d%2=1) (dvd : d ∣ p+1) (h : periodic x d) : x p = x (d-1) := by
  have e : p%d=d-1 := by
    have a := Nat.mod_lt p (show 0<d by omega)
    have b := Nat.add_mod p 1 d
    have zero := Nat.mod_eq_zero_of_dvd dvd
    by_cases z : d=1
    · omega
    rw [Nat.mod_eq_of_lt (by omega : 1 < d)] at b
    by_cases lt : p%d+1 < d
    · rw [Nat.mod_eq_of_lt lt] at b; omega
    omega
  exact (residue h p).symm.trans (congrArg x e)

private theorem regular {p d k : Nat} (op : p%2=1) (od : d%2=1)
    (size : p+1=d*2^k) (hd : d ≤ p) (u : Signal A)
    (ends : u (d-1) = u 0) :
    ∃ j, p ≤ j ∧ j < 2*p ∧ ∀ x, valid p x → first p x u →
      (half x ↔ x j = u (j-p)) := by
  by_cases ok : ∃ y, periodic y d ∧ first p y u
  · obtain ⟨y,a,m⟩ := ok
    refine ⟨p,by omega,by omega,?_⟩
    intro x hx e
    rw [Nat.sub_self]
    rcases hx with b|b
    · exact iff_of_true (oddRoot b op) (by simpa using (b 0).trans (e 0 (by omega)))
    have endY := (endpoint od (show d ∣ p+1 from ⟨_,size⟩) a).trans
      ((m (d-1) (by omega)).trans ends)
    constructor
    · intro h
      have small := (oddPart k od (by rw [← size]; exact b : periodic x (d*2^k))).mp h
      exact (endpoint od ⟨_,size⟩ small).trans ((e (d-1) (by omega)).trans ends)
    · intro hit
      have big : periodic y (p+1) := by
        intro i
        rw [size,Nat.mul_comm d _,times a]
      have eq := complete (by omega : 0 < p+1) b big (by
        intro i hi
        by_cases lt : i < p
        · exact (e i lt).trans (m i lt).symm
        rw [show i=p by omega,hit,endY])
      rw [eq]; exact oddRoot a od
  · obtain ⟨i,hi,ne⟩ := edge (x:=u) (n:=p) (fun flat =>
      ok ⟨fun _ => u 0, fun _ => rfl,fun i h => (flat i h).symm⟩)
    refine ⟨i+1+p,by omega,by omega,?_⟩
    intro x hx e
    have ch : x i ≠ x (i+1) := by rw [e i (by omega),e _ hi]; exact ne
    rw [changeTest op od size hx (fun small => ok ⟨x,small,e⟩) ch,e _ hi,
      Nat.add_sub_cancel]

theorem ordered (A : Type) {p d k : Nat} (hp : 1 < p) (op : p%2=1)
    (od : d%2=1) (size : p+1=d*2^k) : forward A p := by
  have room : d+d ≤ p+1 := by
    cases k with
    | zero => simp at size; omega
    | succ k =>
      have h : 0 < 2^k := Nat.pow_pos (by omega)
      rw [Nat.pow_succ,← Nat.mul_assoc,Nat.mul_two] at size
      have a : d ≤ d*2^k := by simpa using Nat.mul_le_mul_left d h
      omega
  have small : d ≤ p-2 := by omega
  intro z
  by_cases ends : z (d-1) = z 0
  · refine ⟨p-2,by omega,by omega,?_⟩
    intro b c
    let u := fun i => if i < p-2 then z i else if i = p-2 then b else c
    have e : u (d-1) = u 0 := by
      unfold u
      rw [ite_eq_left (by omega : d-1 < p-2),ite_eq_left (by omega : 0 < p-2),ends]
    obtain ⟨j,hj,top,h⟩ := regular op od size (by omega) u e
    refine ⟨j,by omega,top,?_⟩
    intro x y vx vy ex ey xb yb xc yc final
    have joined (v : Signal A) (ev : first (p-2) v z)
        (vb : v (p-2)=b) (vc : v (p-2+1)=c) : first p v u := by
      intro i hi
      unfold u
      split
      · exact ev i (by omega)
      · split
        · rename_i eq; rw [eq,vb]
        · rw [show i=p-2+1 by omega,vc]
    rw [h x vx (joined x ex xb xc),h y vy (joined y ey yb yc),final]
  · refine ⟨p-1,by omega,by omega,?_⟩
    intro b c
    by_cases hit : c = z 0
    · obtain ⟨i,hi,ne⟩ := edge (x:=z) (n:=d) (fun h => ends (h _ (by omega)))
      refine ⟨i+1+p,by omega,by omega,?_⟩
      intro x y vx vy ex ey xb yb xc yc final
      have test (v : Signal A) (hv : valid p v) (ev : first (p-2) v z)
          (vc : v (p-1+1)=c) : half v ↔ v (i+1+p) = z (i+1) := by
        have ch : v i ≠ v (i+1) := by rw [ev i (by omega),ev _ (by omega)]; exact ne
        have bad : ¬ periodic v d := by
          intro h
          have a := endpoint od (show d ∣ p+1 from ⟨_,size⟩) h
          rw [show p-1+1=p by omega,a,ev _ (by omega),hit] at vc
          exact ends vc
        rw [changeTest op od size hv bad ch,ev (i+1) (by omega)]
      rw [test x vx ex xc,test y vy ey yc,final]
    · refine ⟨p-2+(p+1),by omega,by omega,?_⟩
      intro x y vx vy ex ey xb yb xc yc final
      have big (v : Signal A) (hv : valid p v) (ev : first (p-2) v z)
          (vc : v (p-1+1)=c) : periodic v (p+1) := by
        rcases hv with a|a
        · apply False.elim; apply hit
          exact vc.symm.trans ((by simpa [Nat.sub_add_cancel (by omega : 1 ≤ p)] using a 0 :
            v (p-1+1) = v 0).trans (ev 0 (by omega)))
        · exact a
      have a := big x vx ex xc
      have h := big y vy ey yc
      rw [a,h] at final
      have eq := complete (by omega : 0 < p+1) a h (by
        intro i hi
        by_cases lt : i < p-2
        · exact (ex i lt).trans (ey i lt).symm
        by_cases mid : i=p-2
        · rw [mid,final]
        by_cases last : i=p-1
        · rw [last,xb,yb]
        rw [show i=p-1+1 by omega,xc,yc])
      rw [eq]

-- Entire vectors count as single observations here. A coordinate-wise
-- instrument would pay a different cost.
theorem joint {I : Type} {x : Signal (I → A)} {p d k : Nat}
    (op : p%2=1) (od : d%2=1) (size : p+1=d*2^k) (hx : valid p x) :
    half x ↔ ∀ i, half (fun n => x n i) := by
  rcases hx with a|a
  · exact iff_of_true (oddRoot a op) (fun i => oddRoot
      (fun n => congrFun (a n) i : periodic (fun n => x n i) p) op)
  · rw [size] at a
    rw [oddPart k od a]
    have part (i : I) := oddPart (x:=fun n => x n i) k od
      (fun n => congrFun (a n) i : periodic (fun n => x n i) (d*2^k))
    constructor
    · exact fun h i => (part i).mpr (fun n => congrFun (h n) i)
    · exact fun h n => funext (fun i => (part i).mp (h i) n)
end DeepThought.ForwardClock
