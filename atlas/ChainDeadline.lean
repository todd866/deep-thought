import Std
import ChainMemory
namespace DeepThought.ChainDeadline
open DeepThought.ParityChain DeepThought.ChainMemory

-- Times 1 through D here correspond to physical ticks 0 through D-1.
def solves (n D : Nat) (S : Row) :=
  ∀ x y, sized n x → sized n y →
    (∀ t, 0 < t → t ≤ D → S t = true → trace x t = trace y t) → x 0 = y 0

def observes (n D : Nat) (S : Row) :=
  ∀ x y, sized n x → sized n y →
    (∀ t, t < D → S (t+1) = true → trace x t = trace y t) → parity n x = parity n y

private theorem prior (x : Row) (t : Nat) : trace (step x) t = trace x (t+1) := by
  have h : run t (step x) = run (t+1) x := by
    induction t with
    | zero => rfl
    | succ t ih => rw [run,ih]; rfl
  unfold trace; rw [h]

theorem equivalent (n D : Nat) (S : Row) : observes n D S ↔ solves n D S := by
  constructor
  · intro h x y hx hy agree
    have a := h (step x) (step y) (stays hx 1) (stays hy 1) (by
      intro t ht seen; rw [prior,prior]; exact agree _ (by omega) ht seen)
    simpa [telescope,hx n (by omega),hy n (by omega)] using a
  · intro h x y hx hy agree
    let u := run (2^n-1) x
    let v := run (2^n-1) y
    have hu : sized n u := stays hx _
    have hv : sized n v := stays hy _
    have a : step u = x := (reversible (Nat.le_of_lt (show n < 2^n from Nat.lt_two_pow_self)) hx).2
    have b : step v = y := (reversible (Nat.le_of_lt (show n < 2^n from Nat.lt_two_pow_self)) hy).2
    have e := h u v hu hv (by
      intro t lo hi seen
      cases t with
      | zero => omega
      | succ t => rw [← prior,← prior,a,b]; exact agree t hi seen)
    rw [← a,← b,telescope,telescope,hu n (by omega),hv n (by omega),e]

def suffix (p : Nat) (x : Row) : Row := fun i => x (p+i)

private theorem cut (p t : Nat) (x : Row) (i : Nat) :
    run t (suffix p x) i = run t x (p+i) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih => rw [run,run,step,step,ih,ih,Nat.add_assoc]

theorem split (k t : Nat) (x : Row) :
    trace x (2^k+t) = (trace x t ^^ trace (suffix (2^k) x) t) := by
  have e : run (2^k+t) x = run (2^k) (run t x) := by
    rw [Nat.add_comm]
    generalize 2^k = m
    induction m with
    | zero => rfl
    | succ m ih => rw [← Nat.add_assoc,run,ih,run]
  unfold trace
  rw [e,leap,cut,Nat.zero_add,Nat.add_zero]

def stitch (p : Nat) (y z : Row) : Row :=
  fun i => if i < p then trace y i else z (i-p)

private theorem front (p : Nat) (y z : Row) (t : Nat) (h : t < p) :
    trace (stitch p y z) t = y t := by
  calc
    _ = trace (trace y) t := locality t 0 (by
      intro i _ hi; simp [stitch,show i < p by omega])
    _ = y t := by rw [involution]

private theorem rear (p : Nat) (y z : Row) : suffix p (stitch p y z) = z := by
  funext i; simp [suffix,stitch,show ¬ p+i < p by omega]

private theorem fit {r : Nat} {z : Row} (p : Nat) (y : Row) (h : sized r z) :
    sized (p+r) (stitch p y z) := by
  intro i hi
  simp [stitch,show ¬ i < p by omega,h (i-p) (by omega)]

def paired (p : Nat) (S : Row) : Row := fun t => S t && S (p+t)
def hide (S z : Row) : Row :=
  fun t => if S t && decide (0 < t) then false else trace z t

theorem pairRule (k r s : Nat) (hs : s < 2^k) (S : Row) :
    solves (2^k+r) (2^k+s) S ↔ S (2^k) = true ∧ solves r s (paired (2^k) S) := by
  have pos := Nat.two_pow_pos k
  constructor
  · intro h
    constructor
    · let z : Row := fun _ => false
      have hz : sized r z := fun _ _ => rfl
      apply Classical.byContradiction
      intro no
      have a := h _ _ (fit (2^k) (spike 0) hz) (fit (2^k) z hz) (by
        intro t lo hi seen
        by_cases lt : t < 2^k
        · rw [front _ _ _ _ lt,front _ _ _ _ lt]
          simp [spike,z,show t ≠ 0 by omega]
        obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt lt)
        have ne : j ≠ 0 := by intro e; subst j; exact no seen
        rw [split,split,rear,rear,front _ _ _ j (by omega),front _ _ _ j (by omega)]
        simp [spike,ne,z])
      simp [stitch,pos,trace,run,spike,z] at a
    · intro x y hx hy agree
      have a := h _ _ (fit (2^k) (hide S x) hx) (fit (2^k) (hide S y) hy) (by
        intro t lo hi seen
        by_cases lt : t < 2^k
        · rw [front _ _ _ _ lt,front _ _ _ _ lt]
          simp [hide,seen,lo]
        obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt lt)
        rw [split,split,rear,rear,front _ _ _ j (by omega),front _ _ _ j (by omega)]
        by_cases ok : S j && decide (0 < j)
        · have b := Bool.and_eq_true _ _ |>.mp ok
          have e := agree j (of_decide_eq_true b.2) (by omega) (by simp [paired,b.1,seen])
          simp [hide,ok,e]
        · simp [hide,ok])
      simpa [stitch,pos,trace,run,hide] using a
  · rintro ⟨anchor,h⟩ x y hx hy agree
    have e := h (suffix (2^k) x) (suffix (2^k) y)
      (fun i hi => hx _ (by omega)) (fun i hi => hy _ (by omega)) (by
        intro t lo hi both
        obtain ⟨a,b⟩ := (Bool.and_eq_true _ _).mp both
        have q := agree (2^k+t) (by omega) (by omega) b
        rw [split,split,agree t lo (by omega) a] at q
        exact Bool.xor_right_inj.mp q)
    have q := agree (2^k+0) (by omega) (by omega) anchor
    rw [split,split] at q
    change (x 0 ^^ suffix (2^k) x 0) = (y 0 ^^ suffix (2^k) y 0) at q
    rw [e] at q
    exact Bool.xor_left_inj.mp q

def cost (S : Row) : Nat → Nat
  | 0 => 0
  | t+1 => cost S t + (S (t+1)).toNat

private theorem splitCost (S : Row) (p s : Nat) :
    cost S (p+s) = cost S p + cost (suffix p S) s := by
  induction s with
  | zero => rfl
  | succ s ih => rw [← Nat.add_assoc,cost,ih,cost,Nat.add_assoc]; rfl

private theorem monotone {S T : Row} {s : Nat}
    (h : ∀ t, 0 < t → t ≤ s → S t = true → T t = true) : cost S s ≤ cost T s := by
  induction s with
  | zero => exact Nat.le_refl _
  | succ s ih =>
    have a := ih (fun t lo hi => h t lo (by omega))
    rw [cost,cost]
    cases e : S (s+1) with
    | false => simp; omega
    | true => rw [h _ (by omega) (by omega) e]; omega

private theorem anchorCost (S : Row) (p s : Nat) (hs : s < p) (a : S p = true) :
    cost S s + 1 ≤ cost S p := by
  have le : cost S s ≤ cost S (p-1) := by
    obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le (show s ≤ p-1 by omega)
    rw [e,splitCost]; omega
  have e : cost S p = cost S (p-1)+1 := by
    have b : p-1+1=p := by omega
    have q := show cost S (p-1+1) = cost S (p-1) + (S (p-1+1)).toNat from rfl
    rw [b,a] at q
    exact q
  omega

def liftPlan (p s : Nat) (T : Row) : Row := fun t =>
  if t = p then true else if t < p then decide (t ≤ s) && T t else T (t-p)

private theorem liftCost (p s : Nat) (hs : s < p) (T : Row) :
    cost (liftPlan p s T) (p+s) = 1 + 2 * cost T s := by
  have early (j : Nat) (lo : s ≤ j) (hi : j < p) :
      cost (liftPlan p s T) j = cost T s := by
    induction j with
    | zero => have : s=0 := by omega
              subst s; rfl
    | succ j ih =>
      by_cases b : s ≤ j
      · rw [cost,ih b (by omega)]
        simp [liftPlan,hi,show j+1 ≠ p by omega,show ¬j+1 ≤ s by omega]
      · have e : j+1 = s := by omega
        rw [e]
        apply Nat.le_antisymm
        · apply monotone
          intro t a c; simp [liftPlan,show t ≠ p by omega,show t < p by omega,c]
        · apply monotone
          intro t a c; simp [liftPlan,show t ≠ p by omega,show t < p by omega,c]
  have late : cost (suffix p (liftPlan p s T)) s = cost T s := by
    apply Nat.le_antisymm <;> apply monotone <;> intro t a c <;>
      simp [suffix,liftPlan,show t ≠ 0 by omega,show ¬p+t < p by omega]
  have last : cost (liftPlan p s T) p = cost T s + 1 := by
    have e := show cost (liftPlan p s T) (p-1+1) =
      cost (liftPlan p s T) (p-1) + (liftPlan p s T (p-1+1)).toNat from rfl
    rw [show p-1+1=p by omega,early (p-1) (by omega) (by omega)] at e
    simpa [liftPlan] using e
  rw [splitCost,last,late]; omega

def optimal (n D m : Nat) :=
  (∃ S, solves n D S ∧ cost S D = m) ∧ ∀ S, solves n D S → m ≤ cost S D

theorem extend (k r s m : Nat) (hs : s < 2^k) (h : optimal r s m) :
    optimal (2^k+r) (2^k+s) (1+2*m) := by
  obtain ⟨⟨T,ht,eq⟩,low⟩ := h
  constructor
  · refine ⟨liftPlan (2^k) s T, (pairRule _ _ _ hs _).mpr ⟨by simp [liftPlan],?_⟩,by rw [liftCost _ _ hs,eq]⟩
    intro x y hx hy agree
    apply ht x y hx hy
    intro t a b seen
    apply agree t a b
    simp [paired,liftPlan,seen,b,show t < 2^k by omega,show t ≠ 2^k by omega,
      show ¬2^k+t < 2^k by omega]
  · intro S ok
    obtain ⟨a,b⟩ := (pairRule _ _ _ hs _).mp ok
    have u := low _ b
    have v := anchorCost S _ _ hs a
    have c : cost (paired (2^k) S) s ≤ cost S s :=
      monotone fun t _ _ h => ((Bool.and_eq_true _ _).mp h).1
    have e : cost (paired (2^k) S) s ≤ cost (suffix (2^k) S) s :=
      monotone fun t _ _ h => ((Bool.and_eq_true _ _).mp h).2
    rw [splitCost]; omega

theorem single (n D k : Nat) (lo : 0 < n) (hn : n ≤ 2^k) (hd : 2^k ≤ D) :
    optimal n D 1 := by
  constructor
  · let S : Row := fun t => decide (t = 2^k)
    refine ⟨S,?_,?_⟩
    · intro x y hx hy agree
      have e := agree (2^k) (Nat.two_pow_pos _) hd (by simp [S])
      simpa [trace,cycle hn hx,cycle hn hy] using e
    · have zero (m : Nat) (h : m < 2^k) : cost S m = 0 := by
        induction m with
        | zero => rfl
        | succ m ih => simp [cost,ih (by omega),S,show m+1 ≠ 2^k by omega]
      induction D with
      | zero => have := Nat.two_pow_pos k; omega
      | succ D ih =>
        by_cases e : D+1=2^k
        · rw [cost,zero D (by omega)]; simp [S,e]
        · rw [cost,ih (by omega)]; simp [S,e]
  · intro S ok
    by_cases h : ∃ t, 0 < t ∧ t ≤ D ∧ S t = true
    · obtain ⟨t,a,b,c⟩ := h
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le b
      have q := anchorCost S t 0 a c
      rw [splitCost]; omega
    · have e := ok (spike 0) (fun _ => false)
        (by intro i hi; simp [spike,show i ≠ 0 by omega]) (fun _ _ => rfl)
        (fun t a b c => False.elim (h ⟨t,a,b,c⟩))
      contradiction

def budget : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k+1, n, D =>
    if D < 2^k then budget k n D
    else if n ≤ 2^k then 1
    else 1 + 2 * budget k (n-2^k) (D-2^k)

theorem deadline (k n D : Nat) (lo : 0 < n) (fitN : n ≤ D) (hi : D < 2^k) :
    optimal n D (budget k n D) := by
  induction k generalizing n D with
  | zero => simp at hi; omega
  | succ k ih =>
    rw [Nat.pow_succ] at hi
    rw [budget]
    split
    · exact ih n D lo fitN (by omega)
    · split
      · exact single n D k lo (by omega) (by omega)
      · have a := ih (n-2^k) (D-2^k) (by omega) (by omega) (by omega)
        have b := extend k _ _ _ (by omega : D-2^k < 2^k) a
        rwa [Nat.add_sub_of_le (by omega : 2^k ≤ n),Nat.add_sub_of_le (by omega : 2^k ≤ D)] at b
end DeepThought.ChainDeadline
