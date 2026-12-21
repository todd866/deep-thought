import Std
import ParityChain
namespace DeepThought.ChainMemory
open DeepThought.ParityChain

def trace (x : Row) : Row := fun t => run t x 0
def pad (y : Row) : Row
  | 0 => false
  | t+1 => y t

-- Turning the record into a new initial row exchanges time and space.
theorem transpose (x : Row) (i t : Nat) : run i (trace x) t = run t x i := by
  induction i generalizing t with
  | zero => rfl
  | succ i ih =>
    rw [run,step,ih,ih,run,step]
    simp

theorem involution (x : Row) : trace (trace x) = x := by
  funext i
  exact transpose x i 0

private theorem shift (n i : Nat) (y : Row) : run n (pad y) (i+1) = run n y i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [run,run,step,step,ih,ih]

theorem parityTrace (n : Nat) (x : Row) : parity n x = run n (pad (trace x)) 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [parity,ih,run,step,shift n 0,transpose]
    rfl

-- Enumerate all subset sums of the distinct powers of two in n.
inductive Mask : Nat → List Nat → Nat → Prop where
  | base : Mask 0 [0] 0
  | grow {m k w : Nat} {L : List Nat} (prev : Mask m L w) (lt : m < 2^k) :
      Mask (m+2^k) (L ++ L.map (fun j => j+2^k)) (w+1)

theorem existsMask (k n : Nat) (h : n < 2^k) : ∃ L w, Mask n L w := by
  induction k generalizing n with
  | zero =>
    simp at h
    subst n
    exact ⟨_,_,.base⟩
  | succ k ih =>
    rw [Nat.pow_succ] at h
    by_cases a : n < 2^k
    · exact ih n a
    obtain ⟨L,w,p⟩ := ih (n-2^k) (by omega)
    have q := Mask.grow (k:=k) p (by omega)
    rw [Nat.sub_add_cancel (by omega : 2^k ≤ n)] at q
    exact ⟨_,_,q⟩

variable {n w : Nat} {L : List Nat}

private theorem bounds (p : Mask n L w) : 0 ∈ L ∧ ∀ i ∈ L, i ≤ n := by
  induction p with
  | base => simp
  | @grow m k w L _ lt ih =>
    refine ⟨List.mem_append_left _ ih.1,?_⟩
    intro i hi
    rcases List.mem_append.mp hi with a|a
    · have := ih.2 i a; omega
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp a
      have := ih.2 j hj; omega

private theorem uniqueShift (L : List Nat) (c : Nat) (h : L.Nodup) :
    (L.map (fun j => j+c)).Nodup := by
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp h
    exact List.nodup_cons.mpr ⟨by simpa using ha,ih hl⟩

theorem size (p : Mask n L w) : L.Nodup ∧ L.length = 2^w := by
  induction p with
  | base => simp
  | @grow m k w L prev lt ih =>
    constructor
    · refine List.nodup_append.mpr ⟨ih.1,uniqueShift L _ ih.1,?_⟩
      intro a ha b hb
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
      have := (bounds prev).2 a ha
      omega
    · simp [ih.2,Nat.pow_succ,Nat.mul_two]

def fold : List Nat → Row → Bool
  | [], _ => false
  | j::js, y => y j ^^ fold js y

private theorem append (A B : List Nat) (y : Row) :
    fold (A++B) y = (fold A y ^^ fold B y) := by
  induction A <;> simp_all [fold]

private theorem translated (L : List Nat) (c i : Nat) (y : Row) :
    fold (L.map (fun j => j+c)) (fun j => y (i+j)) =
      fold L (fun j => y (i+c+j)) := by
  induction L <;> simp_all [fold,Nat.add_comm,Nat.add_left_comm]

theorem expand (p : Mask n L w) (y : Row) (i : Nat) :
    run n y i = fold L (fun j => y (i+j)) := by
  induction p generalizing i with
  | base => simp [fold,run]
  | @grow m k w L _ _ ih =>
    have a (v : Nat) : run (m+v) y = run v (run m y) := by
      induction v with
      | zero => rfl
      | succ v ihv => rw [← Nat.add_assoc,run,ihv,run]
    rw [a,leap,ih,ih,append,translated]

theorem decode (p : Mask n L w) (x : Row) : parity n x = fold L (pad (trace x)) := by
  simpa using (parityTrace n x).trans (expand p (pad (trace x)) 0)

private theorem matchFold {a b : Row} (h : ∀ j ∈ L, a j = b j) :
    fold L a = fold L b := by
  induction L with
  | nil => rfl
  | cons j L ih =>
    rw [fold,fold,h j (by simp),ih (fun i hi => h i (by simp [hi]))]

-- Every n-tick record is physically realised by an n-cell initial row.
theorem realise (n : Nat) (y : Row) : ∃ x, sized n x ∧ ∀ t < n, trace x t = y t := by
  let x := fun i => if i < n then trace y i else false
  refine ⟨x,fun i hi => by simp [x,show ¬ i < n by omega],?_⟩
  intro t ht
  calc
    trace x t = trace (trace y) t := locality t 0 (by
      intro j _ hj; simp [x,show j < n by omega])
    _ = y t := by rw [involution]

private theorem lone (L : List Nat) (j : Nat) (h : L.Nodup) :
    fold L (spike j) = decide (j ∈ L) := by
  induction L with
  | nil => simp [fold]
  | cons a L ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp h
    rw [fold,ih hl]
    by_cases e : a = j
    · subst a; simp [spike,ha]
    · simp [spike,e,Ne.symm e]

def sufficesFor (n : Nat) (keep : Nat → Prop) :=
  ∀ x y, sized n x → sized n y →
    (∀ t < n, keep t → trace x t = trace y t) → parity n x = parity n y

private theorem fromRecord (p : Mask n L w) (x y : Row)
    (h : ∀ t < n, trace x t = y t) : parity n x = fold L (pad y) := by
  rw [decode p]
  apply matchFold
  intro j hj
  have b := (bounds p).2 j hj
  cases j with
  | zero => rfl
  | succ t => exact h t (by omega)

theorem exactMask (p : Mask n L w) (keep : Nat → Prop) :
    sufficesFor n keep ↔ ∀ t, t+1 ∈ L → keep t := by
  constructor
  · intro h j hj
    apply Classical.byContradiction
    intro miss
    obtain ⟨x,hx,ax⟩ := realise n (spike j)
    obtain ⟨y,hy,ay⟩ := realise n (fun _ => false)
    have eq := h x y hx hy (by
      intro t ht seen
      rw [ax t ht,ay t ht]
      simp [spike,show t ≠ j by intro e; subst t; contradiction])
    have a : pad (spike j) = spike (j+1) := by
      funext i; cases i <;> simp [pad,spike]
    have b : fold L (pad (fun _ => false)) = false := by
      have z : pad (fun _ => false) = fun _ => false := by funext i; cases i <;> rfl
      rw [z]
      clear eq p hj
      induction L <;> simp_all [fold]
    rw [fromRecord p _ _ ax,fromRecord p _ _ ay,a,b,lone _ _ (size p).1] at eq
    simp [hj] at eq
  · intro all x y _ _ agree
    rw [decode p,decode p]
    apply matchFold
    intro j hj
    have b := (bounds p).2 j hj
    cases j with
    | zero => rfl
    | succ t => exact agree t (by omega) (all t hj)

end DeepThought.ChainMemory
