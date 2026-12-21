import ClockCompletion
namespace DeepThought.DyadicClock
open DeepThought.ForwardClock DeepThought.ClockCompletion
variable {I A B : Type}

-- Numerator n at resolution k denotes time n / 2^k.
def offset (p k n : Nat) := n*(p/2+1)^k
def move (p : I → Nat) (k n : Nat) (x : Bank I A) : Bank I A :=
  fun t i => x (t+offset (p i) k n) i

private theorem mult {m n p : Nat} (h : m%p=n%p) (a : Nat) :
    m*a%p=n*a%p := by rw [Nat.mul_mod,h,← Nat.mul_mod]

theorem reduce (p k n : Nat) (o : p%2=1) : offset p k (n*2^k)%p=n%p := by
  unfold offset
  rw [Nat.mul_assoc,← Nat.mul_pow,show 2*(p/2+1)=1+p by omega,Nat.mul_mod,
      Nat.pow_mod,Nat.add_mod_right,← Nat.pow_mod,Nat.one_pow,← Nat.mul_mod,Nat.mul_one]

theorem same {p : I → Nat} {x : Bank I A} (h : cycles p x) (i : I)
    {m n : Nat} (a : m%p i=n%p i) (t : Nat) : x (t+m) i=x (t+n) i := by
  have modEq (r : Nat) : x (t+(r%p i)) i=x (t+r) i := by
    have many (j u : Nat) : x (u+p i*j) i=x u i := by
      induction j with
      | zero => simp
      | succ j ih => rw [Nat.mul_succ,← Nat.add_assoc,h i,ih]
    have e := many (r/p i) (t+(r%p i))
    rw [Nat.add_assoc,Nat.mod_add_div] at e
    exact e.symm
  rw [← modEq m,← modEq n,a]

theorem compose (p : I → Nat) (k n m : Nat) (x : Bank I A) :
    move p k n (move p k m x) = move p k (n+m) x := by
  funext t i; unfold move offset; rw [Nat.add_mul,Nat.add_assoc]

theorem refineGrid {p : I → Nat} (odd : ∀ i, p i%2=1) {x : Bank I A}
    (h : cycles p x) (k n : Nat) : move p (k+1) (2*n) x = move p k n x := by
  funext t i
  apply same h i
  unfold offset
  rw [Nat.pow_succ,Nat.mul_comm 2 n,← Nat.mul_assoc,Nat.mul_right_comm n,
      Nat.mul_assoc,show 2*(p i/2+1)=1+p i by have := odd i; omega,
      Nat.mul_mod,Nat.add_mod_right,← Nat.mul_mod,Nat.mul_one]

theorem tick {p : I → Nat} (odd : ∀ i, p i%2=1) {x : Bank I A}
    (h : cycles p x) (k n : Nat) : move p k (n*2^k) x = shift n x := by
  funext t i; exact same h i (reduce _ k n (odd i)) t

theorem preserves {p : I → Nat} (odd : ∀ i, p i%2=1) {x y : Bank I A}
    (h : cycles p x) (hy : close x y) (k n : Nat) : close x (move p k n y) := by
  intro L
  obtain ⟨P,o,dvd⟩ := common p odd L
  obtain ⟨m,e⟩ := hy L
  let r := offset P k n
  refine ⟨r+m,?_⟩
  intro i hi t
  have eq : r*2^k%p i=n%p i := by
    have a : r*2^k%P=n%P := by
      unfold r offset
      rw [Nat.mul_right_comm]
      exact reduce P k n o
    rw [← Nat.mod_mod_of_dvd _ (dvd i hi),a,Nat.mod_mod_of_dvd _ (dvd i hi)]
  have b : offset (p i) k n%p i=r%p i :=
    (mult eq.symm _).trans (reduce _ k r (odd i))
  exact (same (inherited h hy) i b t).trans ((e i hi (t+r)).trans
    (by unfold shift; rw [Nat.add_assoc]))

-- One finite target, one uniform numerator budget for all resolutions.
theorem revisit {p : I → Nat} (odd : ∀ i, p i%2=1) {x : Bank I A}
    (h : cycles p x) (L : List I) :
    ∃ P : Nat, ∀ y, close x y → ∀ k, ∃ n, 0 < n ∧ n ≤ P ∧
      ∀ i ∈ L, sync y (move p k n x) i := by
  obtain ⟨P,o,dvd⟩ := common p odd L
  refine ⟨P,?_⟩
  intro y hy k
  obtain ⟨m,e⟩ := hy L
  let r := m*2^k%P
  let n := if r=0 then P else r
  have lt : r<P := Nat.mod_lt _ (by omega)
  have a : n%P=m*2^k%P := by
    change n%P=r
    unfold n; split
    · rename_i eq; rw [Nat.mod_self,eq]
    · exact Nat.mod_eq_of_lt lt
  refine ⟨n,by unfold n; split <;> omega,by unfold n; split <;> omega,?_⟩
  intro i hi t
  have b : n%p i=m*2^k%p i := by
    rw [← Nat.mod_mod_of_dvd _ (dvd i hi),a,Nat.mod_mod_of_dvd _ (dvd i hi)]
  have v : offset (p i) k n%p i=m%p i :=
    (mult b _).trans (reduce _ k m (odd i))
  exact (e i hi t).trans (same h i v.symm t)

-- Every point of this closure has the same finite-channel possibilities.
theorem rebase {p : I → Nat} (odd : ∀ i, p i%2=1) {x y z : Bank I A}
    (h : cycles p x) (hy : close x y) (hz : close x z) : close y z := by
  intro L
  obtain ⟨P,o,dvd⟩ := common p odd L
  obtain ⟨a,u⟩ := hy L
  obtain ⟨b,v⟩ := hz L
  let r := P-a%P
  have lt := Nat.mod_lt a (show 0<P by omega)
  have eq : (b+r+a)%P=b%P := by
    have q : (r+a)%P=0 := by
      rw [← Nat.add_mod_mod,show r+a%P=P by unfold r; omega,Nat.mod_self]
    rw [Nat.add_assoc,Nat.add_mod,q,Nat.add_zero,Nat.mod_mod]
  refine ⟨b+r,?_⟩
  intro i hi t
  have e : (b+r+a)%p i=b%p i := by
    rw [← Nat.mod_mod_of_dvd _ (dvd i hi),eq,Nat.mod_mod_of_dvd _ (dvd i hi)]
  refine (v i hi t).trans ((same h i e.symm t).trans ?_)
  rw [← Nat.add_assoc]
  exact (u i hi (t+(b+r))).symm

-- B*n < 2^k says that the positive time n/2^k is below 1/B.
theorem early {p : I → Nat} (odd : ∀ i, p i%2=1) {x y z : Bank I A}
    (h : cycles p x) (hy : close x y) (hz : close x z) (L : List I) (B : Nat) :
    ∃ k n, 0 < n ∧ B*n < 2^k ∧ ∀ i ∈ L, sync z (move p k n y) i := by
  obtain ⟨P,all⟩ := revisit odd (inherited h hy) L
  obtain ⟨n,pos,le,a⟩ := all z (rebase odd h hy hz) (B*P)
  exact ⟨B*P,n,pos,Nat.lt_of_le_of_lt (Nat.mul_le_mul_left B le) Nat.lt_two_pow_self,a⟩

def readable (x : Bank I A) (f : Bank I A → B) :=
  ∀ z, close x z → ∃ L : List I, ∀ w, close x w → (∀ i ∈ L, sync z w i) → f z = f w

def steady (p : I → Nat) (f : Bank I A → B) (y : Bank I A) :=
  ∃ D : Nat, 0 < D ∧ ∀ k n, 0 < n → D*n < 2^k → f (move p k n y) = f y

theorem rigidity {p : I → Nat} (odd : ∀ i, p i%2=1) {x y : Bank I A}
    (h : cycles p x) (hy : close x y) (f : Bank I A → B) (locality : readable x f) :
    steady p f y ↔ ∀ z, close x z → f z = f y := by
  constructor
  · rintro ⟨D,_,s⟩ z hz
    obtain ⟨L,loc⟩ := locality z hz
    obtain ⟨k,n,pos,small,e⟩ := early odd h hy hz L D
    exact (loc _ (preserves odd h hy k n) e).trans (s k n pos small)
  · exact fun c => ⟨1,by decide,fun k n _ _ => c _ (preserves odd h hy k n)⟩
end DeepThought.DyadicClock
