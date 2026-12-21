import Std
namespace DeepThought.ParityChain

abbrev Row := Nat → Bool
def sized (n : Nat) (x : Row) := ∀ i, n ≤ i → x i = false
def step (x : Row) : Row := fun i => x i ^^ x (i+1)
def run : Nat → Row → Row
  | 0, x => x
  | t+1, x => step (run t x)
def parity : Nat → Row → Bool
  | 0, _ => false
  | n+1, x => parity n x ^^ x n

theorem stays {x : Row} {n : Nat} (h : sized n x) (t : Nat) : sized n (run t x) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    intro i hi
    simp [run,step,ih i hi,ih (i+1) (by omega)]

private theorem add (u v : Nat) (x : Row) : run (u+v) x = run v (run u x) := by
  induction v with
  | zero => rfl
  | succ v ih => rw [← Nat.add_assoc,run,ih,run]

private theorem cancel (a b c : Bool) : ((a ^^ b) ^^ (b ^^ c)) = (a ^^ c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem leap (k : Nat) (x : Row) (i : Nat) :
    run (2^k) x i = (x i ^^ x (i+2^k)) := by
  induction k generalizing x i with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_two,add,ih,ih,ih,← Nat.add_assoc,cancel]

theorem cycle {n k : Nat} (hn : n ≤ 2^k) {x : Row} (h : sized n x) :
    run (2^k) x = x := by
  funext i
  rw [leap,h (i+2^k) (by omega),Bool.xor_false]

private theorem many {n k : Nat} (hn : n ≤ 2^k) {x : Row} (h : sized n x)
    (q : Nat) : run (2^k*q) x = x := by
  induction q with
  | zero => simp [run]
  | succ q ih => rw [Nat.mul_succ,add,ih,cycle hn h]

def returns (n t : Nat) := ∀ x, sized n x → run t x 0 = x 0
def spike (j : Nat) : Row := fun i => decide (i = j)

private theorem twicePeriod (n t k : Nat) (hn : 2^k < n) (h : returns n t)
    (prev : 2^k ∣ t) : 2^(k+1) ∣ t := by
  obtain ⟨q,hq⟩ := prev
  by_cases even : q%2 = 0
  · obtain ⟨m,hm⟩ := Nat.dvd_of_mod_eq_zero even
    exact ⟨m, by rw [hq,hm,Nat.pow_succ,Nat.mul_assoc]⟩
  let j := 2^k
  have pos : 0 < j := Nat.pow_pos (by decide)
  have a := h (spike j) (by intro i hi; simp [spike,show i ≠ j by unfold j; omega])
  have c : run (2^(k+1)*(q/2)) (spike j) = spike j :=
    many (n:=j+1) (by rw [Nat.pow_succ]; change j+1 ≤ j*2; omega)
      (by intro i hi; simp [spike,show i ≠ j by omega]) _
  have eq : t = 2^(k+1)*(q/2) + 2^k := by
    rw [Nat.pow_succ 2 k,Nat.mul_assoc,← Nat.mul_succ,hq]
    congr 1
    omega
  rw [eq,add,c,leap] at a
  simp [spike,j] at a

theorem required (n t k : Nat) (hn : 2^k < n) (h : returns n t) : 2^(k+1) ∣ t := by
  induction k with
  | zero => exact twicePeriod _ _ _ hn h (Nat.one_dvd _)
  | succ k ih =>
    apply twicePeriod _ _ _ hn h
    rw [Nat.pow_succ] at hn
    exact ih (by omega)

theorem telescope (n : Nat) (x : Row) : parity n (step x) = (x 0 ^^ x n) := by
  induction n with
  | zero => simp [parity]
  | succ n ih => rw [parity,ih,step,cancel]

theorem reversible {n k : Nat} (hn : n ≤ 2^k) {x : Row} (h : sized n x) :
    run (2^k-1) (step x) = x ∧ step (run (2^k-1) x) = x := by
  have e : 2^k-1+1 = 2^k := Nat.sub_add_cancel (Nat.pow_pos (by decide))
  have a := cycle hn h
  constructor
  · change run (2^k-1) (run 1 x) = x
    rw [← add,Nat.add_comm,e,a]
  · change run (2^k-1+1) x = x
    rw [e,a]

def reads (n t : Nat) := ∀ x, sized n x → run t x 0 = parity n x

theorem snapshot (n t k : Nat) (lo : 2^k < n) (hi : n ≤ 2^(k+1)) :
    reads n t ↔ 2^(k+1) ∣ t+1 := by
  constructor
  · intro read
    apply required _ _ _ lo
    intro x h
    rw [Nat.add_comm,add]
    have s := read (step x) (stays h 1)
    rw [telescope,h n (by omega),Bool.xor_false] at s
    exact s
  · rintro ⟨q,hq⟩ x h
    let y := run (2^(k+1)-1) x
    have hy : sized n y := stays h (2^(k+1)-1)
    have back : step y = x := (reversible hi h).2
    have a : run (t+1) y = y := by rw [hq]; exact many hi hy q
    rw [Nat.add_comm,add] at a
    change run t (step y) = y at a
    rw [← back,a,telescope,hy n (by omega),Bool.xor_false]

theorem history {x y : Row} (n : Nat) (i : Nat)
    (h : ∀ t, t < n → run t x i = run t y i) :
    ∀ j, j < n → x (i+j) = y (i+j) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    intro j hj
    cases j with
    | zero => exact h 0 (by omega)
    | succ j =>
      have a : ∀ t, t < n → run t x (i+1) = run t y (i+1) := by
        intro t ht
        have b := h (t+1) (by omega)
        simp only [run,step,h t (by omega)] at b
        exact Bool.xor_right_inj.mp b
      rw [show i+(j+1) = i+1+j by omega]
      exact ih (i+1) a j (by omega)

theorem locality {x y : Row} (t i : Nat) (h : ∀ j, i ≤ j → j ≤ i+t → x j = y j) :
    run t x i = run t y i := by
  induction t generalizing i with
  | zero => exact h i (by omega) (by omega)
  | succ t ih =>
    rw [run,run,step,step,ih i (fun j a b => h j a (by omega)),
      ih (i+1) (fun j a b => h j (by omega) (by omega))]

theorem shortHistory (m : Nat) :
    ∃ x y, sized (m+1) x ∧ sized (m+1) y ∧
      (∀ t, t < m → run t x 0 = run t y 0) ∧ parity (m+1) x ≠ parity (m+1) y := by
  let z : Row := fun _ => false
  have a : ∀ i, i < m → z i = spike m i := by
    intro i hi; simp [z,spike,show i ≠ m by omega]
  refine ⟨z,spike m,fun _ _ => rfl,?_,?_,?_⟩
  · intro i hi; simp [spike,show i ≠ m by omega]
  · intro t ht; exact locality t 0 (fun j _ hj => a j (by omega))
  · have b (k : Nat) (hk : k ≤ m) : parity k z = parity k (spike m) := by
      induction k with
      | zero => rfl
      | succ k ih => rw [parity,parity,ih (by omega),a k (by omega)]
    rw [parity,parity,b m (by omega)]
    simp [spike,z]

def mix (x y : Row) : Row := fun i => x i ^^ y i

theorem linear (t : Nat) (x y : Row) : run t (mix x y) = mix (run t x) (run t y) := by
  have interchange (a b c d : Bool) : ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
    cases a <;> cases b <;> cases c <;> cases d <;> rfl
  induction t with
  | zero => rfl
  | succ t ih =>
    funext i
    rw [run,ih,run,run]
    exact interchange _ _ _ _

private theorem combined (n : Nat) (x y : Row) :
    parity n (mix x y) = (parity n x ^^ parity n y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [parity,ih,parity,parity]
    unfold mix
    simp [Bool.xor_left_comm,Bool.xor_comm]

private theorem fits {n : Nat} {x y : Row} (hx : sized n x) (hy : sized n y) :
    sized n (mix x y) := by
  intro i hi
  simp [mix,hx i hi,hy i hi]

theorem pairing (n t : Nat) (hn : 0 < n) (bad : ¬ reads n t) :
    ∃ F : Row → Row, ∀ x, sized n x → sized n (F x) ∧ F (F x) = x ∧
      run t (F x) 0 = run t x 0 ∧ parity n (F x) ≠ parity n x := by
  let e := spike 0
  have he : sized n e := by intro i hi; simp [e,spike,show i ≠ 0 by omega]
  have ee (k : Nat) : run k e = e := by
    induction k with
    | zero => rfl
    | succ k ih => rw [run,ih]; funext i; simp [step,e,spike]
  have pe (m : Nat) : parity (m+1) e = true := by
    induction m with
    | zero => rfl
    | succ m ih => rw [parity,ih]; simp [e,spike]
  have en : parity n e = true := by simpa [Nat.sub_add_cancel hn] using pe (n-1)
  unfold reads at bad
  simp only [Classical.not_forall] at bad
  obtain ⟨z,hz,ne⟩ := bad
  have witness : ∃ u, sized n u ∧ run t u 0 = false ∧ parity n u = true := by
    cases a : run t z 0 with
    | false => exact ⟨z,hz,a,by cases b : parity n z <;> simp_all⟩
    | true =>
      refine ⟨mix z e,fits hz he,?_,?_⟩
      · rw [linear,ee]; simp [mix,a,e,spike]
      · rw [combined,en]; cases b : parity n z <;> simp_all
  obtain ⟨u,hu,zero,one⟩ := witness
  refine ⟨fun x => mix x u,fun x hx => ⟨fits hx hu,?_,?_,?_⟩⟩
  · funext i; simp [mix]
  · rw [linear]; simp [mix,zero]
  · rw [combined,one]; simp

end DeepThought.ParityChain
