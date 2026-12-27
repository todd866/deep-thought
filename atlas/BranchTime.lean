import Mathlib

/-! No supplied deadline. Each internal register locally exchanges its blank
with the XOR of two present children. All registers use the old state. -/
namespace DeepThought.BranchTime
open Function

abbrev Cell := Option Bool

def Tree : ℕ → Type
  | 0 => Cell
  | n+1 => Cell × Tree n × Tree n

def Word : ℕ → Type
  | 0 => Bool
  | n+1 => Word n × Word n

def root : (n : ℕ) → Tree n → Cell
  | 0,x => x
  | _+1,t => t.1

def gate : Cell → Cell → Equiv.Perm Cell
  | some a, some b => Equiv.swap none (some (a ^^ b))
  | _, _ => Equiv.refl _

def tick : (n : ℕ) → Equiv.Perm (Tree n)
  | 0 => Equiv.refl _
  | n+1 =>
    let p := tick n
    { toFun := fun t => (gate (root n t.2.1) (root n t.2.2) t.1, p t.2.1, p t.2.2)
      invFun := fun t =>
        let a := p.symm t.2.1
        let b := p.symm t.2.2
        ((gate (root n a) (root n b)).symm t.1, a, b)
      left_inv := by rintro ⟨a,b,c⟩; simp; rfl
      right_inv := by rintro ⟨a,b,c⟩; simp; rfl }

def prepare : (n : ℕ) → Word n → Tree n
  | 0,b => some b
  | n+1,(x,y) => (none,prepare n x,prepare n y)

def parity : (n : ℕ) → Word n → Bool
  | 0,b => b
  | n+1,(x,y) => parity n x ^^ parity n y

def run (n : ℕ) (x : Word n) (t : ℕ) := (tick n)^[t] (prepare n x)
def showBit (p b : Bool) : Cell := if p then some b else none

theorem branch (n : ℕ) (x y : Word n) (t : ℕ) :
    (run (n+1) (x,y) t).2 = (run n x t,run n y t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    unfold run at *
    simp only [iterate_succ_apply']
    change (tick n _ ,tick n _) = _
    rw [ih]

theorem local_rule (n : ℕ) (x y : Word n) (t : ℕ) :
    root (n+1) (run (n+1) (x,y) (t+1)) =
      gate (root n (run n x t)) (root n (run n y t))
        (root (n+1) (run (n+1) (x,y) t)) := by
  have e := branch n x y t
  unfold run at *
  rw [iterate_succ_apply']
  change gate (root n _) (root n _) _ = _
  rw [e]; rfl

theorem update (p q a b : Bool) :
    gate (showBit p a) (showBit p b) (showBit q (a ^^ b)) =
      showBit (p ^^ q) (a ^^ b) := by
  cases p <;> cases q <;> simp [showBit,gate]

def ready (t n : ℕ) : Bool := decide (t.choose n % 2 = 1)

theorem pascal (t n : ℕ) : ready (t+1) (n+1) = (ready t n ^^ ready t (n+1)) := by
  unfold ready
  rw [Nat.choose_succ_succ]
  generalize t.choose n = a
  generalize t.choose (n+1) = b
  by_cases x : a % 2 = 1 <;> by_cases y : b % 2 = 1 <;>
    simp [x,y] <;> omega

theorem record (n : ℕ) (x : Word n) (t : ℕ) :
    root n (run n x t) = showBit (ready t n) (parity n x) := by
  induction t generalizing n with
  | zero =>
    cases n with
    | zero => rfl
    | succ n => rcases x with ⟨a,b⟩; simp [run,prepare,root,showBit,ready]; rfl
  | succ t ih =>
    cases n with
    | zero => simp [run,tick,prepare,root,showBit,ready,parity]; rfl
    | succ n =>
      rcases x with ⟨a,b⟩
      rw [local_rule,ih n a,ih n b,ih (n+1) (a,b),parity,pascal,update]

theorem waiting (n : ℕ) (x : Word n) (t : ℕ) (lt : t < n) :
    root n (run n x t) = none := by
  simp [record,showBit,ready,Nat.choose_eq_zero_of_lt lt]

theorem first (n : ℕ) (x : Word n) :
    root n (run n x n) = some (parity n x) := by simp [record,showBit,ready]

theorem advance (n : ℕ) (x : Word n) (t d : ℕ) :
    (tick n)^[d] (run n x t) = run n x (t+d) := by
  rw [run,run,← iterate_add_apply,Nat.add_comm]

theorem distinct_ages (n : ℕ) (x y : Word n) (i j : ℕ) (lt : i < j) (le : j ≤ n) :
    run n x i ≠ run n y j := by
  intro e
  have a := congrArg (fun s => root n ((tick n)^[n-j] s)) e
  simp only [advance,Nat.add_sub_of_le le,waiting n x (i+(n-j)) (by omega),first] at a
  contradiction

theorem prepared (n : ℕ) : Injective (prepare n) := by
  induction n with
  | zero => exact fun a b h => Option.some.inj h
  | succ n ih =>
    rintro ⟨a,b⟩ ⟨c,d⟩ e
    have both : (prepare n a,prepare n b) = (prepare n c,prepare n d) :=
      congrArg (fun s : Tree (n+1) => s.2) e
    exact Prod.ext (ih (congrArg Prod.fst both)) (ih (congrArg Prod.snd both))

theorem remembers (n : ℕ) (x y : Word n) (i j : ℕ) (a : i ≤ n) (b : j ≤ n)
    (e : run n x i = run n y j) : x = y ∧ i = j := by
  rcases lt_trichotomy i j with l | l | l
  · exact (distinct_ages n x y i j l b e).elim
  · subst j
    exact ⟨prepared n (((tick n).injective.iterate i) e),rfl⟩
  · exact (distinct_ages n y x j i l a e.symm).elim

-- Over two identical blocks of updates, the middle term occurs twice.
theorem cancel (a b c : Bool) : ((a ^^ b) ^^ (b ^^ c)) = (a ^^ c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem block (r t n : ℕ) :
    ready (t+2^r) n =
      if n < 2^r then ready t n else (ready t (n-2^r) ^^ ready t n) := by
  induction r generalizing t n with
  | zero =>
    cases n with
    | zero => simp [ready]
    | succ n => simp [pascal]
  | succ r ih =>
    rw [pow_succ,Nat.mul_two,← Nat.add_assoc,ih (t+2^r) n,ih t n]
    by_cases lo : n < 2^r
    · simp [lo,show n < 2^r + 2^r by omega]
    rw [ite_eq_right lo,ite_eq_right lo,ih t (n-2^r)]
    by_cases mid : n < 2^r+2^r
    · rw [ite_eq_left mid,ite_eq_left (show n-2^r < 2^r by omega)]
      cases ready t (n-2^r) <;> cases ready t n <;> rfl
    · rw [ite_eq_right mid,ite_eq_right (show ¬ n-2^r < 2^r by omega),cancel,Nat.sub_sub]

def Cycle (n : ℕ) (x : Word n) (p : ℕ) :=
  ∀ t, root n (run n x (t+p)) = root n (run n x t)

theorem rhythm (n : ℕ) (x : Word n) (r : ℕ) (lt : n < 2^r) : Cycle n x (2^r) := by
  intro t
  rw [record,record,block,ite_eq_left lt]

theorem long_cycle (n : ℕ) (x : Word n) (p : ℕ) (pos : 0 < p) (h : Cycle n x p) : n < p := by
  by_contra! le
  have e := h (n-p)
  rw [Nat.sub_add_cancel le,first,waiting _ _ (n-p) (by omega)] at e
  contradiction

theorem shortest (n : ℕ) (x : Word n) (r : ℕ) (a : 2^r ≤ n) (b : n < 2^(r+1)) :
    Cycle n x (2^(r+1)) ∧ ∀ p, 0 < p → Cycle n x p → 2^(r+1) ≤ p := by
  have c := rhythm n x _ b
  refine ⟨c,fun p pos h => ?_⟩
  by_contra! small
  have sub : Cycle n x (2^(r+1)-p) := by
    intro t
    rw [← h (t+(2^(r+1)-p)),Nat.add_assoc,Nat.sub_add_cancel small.le,c]
  have l := long_cycle n x _ pos h
  have k := long_cycle n x _ (by omega) sub
  rw [pow_succ] at k
  omega

-- A competing family can have arbitrary local memory, even a rule
-- varying with depth and step. Inputs are initially confined to leaves.
structure Relay (S : Type) where
  atNode : (n : ℕ) → Word n → ℕ → S
  init : ∀ n (x y : Word (n+1)), atNode (n+1) x 0 = atNode (n+1) y 0
  rule : ℕ → ℕ → S → S → S → S
  step : ∀ n (x y : Word n) t, atNode (n+1) (x,y) (t+1) =
    rule n t (atNode (n+1) (x,y) t) (atNode n x t) (atNode n y t)

def exampleRelay : Relay Cell where
  atNode n x t := root n (run n x t)
  init n _ _ := (waiting _ _ _ (Nat.succ_pos n)).trans (waiting _ _ _ (Nat.succ_pos n)).symm
  rule _ _ q a b := gate a b q
  step := local_rule

def toggle : (n : ℕ) → Word n → Word n
  | 0,b => !(show Bool from b)
  | n+1,(a,b) => (toggle n a,b)

theorem toggles (n : ℕ) (x : Word n) : parity n (toggle n x) = !(parity n x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases x with ⟨a,b⟩
    rw [toggle,parity,parity,ih]
    cases parity n a <;> cases parity n b <;> rfl

variable {S : Type} (R : Relay S)

theorem cone (n : ℕ) (x y : Word n) (t : ℕ) (e : t < n) :
    R.atNode n x t = R.atNode n y t := by
  induction t generalizing n with
  | zero =>
    cases n with
    | zero => omega
    | succ n => exact R.init n x y
  | succ t ih =>
    cases n with
    | zero => omega
    | succ n =>
      rcases x with ⟨a,b⟩
      rcases y with ⟨c,d⟩
      rw [R.step,R.step,ih (n+1) (a,b) (c,d) (by omega),
        ih n a c (by omega),ih n b d (by omega)]

-- The first nonblank is the answer. No common time is supplied.
theorem speed_limit (n : ℕ) (read : S → Cell) (time : Word n → ℕ)
    (before : ∀ x i, i < time x → read (R.atNode n x i) = none)
    (done : ∀ x, read (R.atNode n x (time x)) = some (parity n x))
    (x : Word n) : n ≤ time x := by
  by_contra! lt
  let y := toggle n x
  have seen (i : ℕ) (hi : i < n) := congrArg read (cone R n x y i hi)
  rcases lt_trichotomy (time x) (time y) with a | a | a
  · have e := seen (time x) lt
    rw [done,before y _ a] at e
    contradiction
  · have e := seen (time x) lt
    rw [done,a,done] at e
    unfold y at e
    rw [toggles] at e
    exact (by decide : ∀ b : Bool, b ≠ !b) _ (Option.some.inj e)
  · have e := seen (time y) (a.trans lt)
    rw [done,before x _ a] at e
    contradiction

-- Sample just the presence of a value in a single register at height
-- n on the leftmost branch of a larger tree.
def sensor (n : ℕ) : (m : ℕ) → Tree (n+m) → Bool
  | 0,s => (root n s).isSome
  | m+1,s => sensor n m s.2.1

theorem sense (n m : ℕ) (x : Word (n+m)) (t : ℕ) :
    sensor n m (run (n+m) x t) = ready t n := by
  induction m with
  | zero =>
    change (root n (run n x t)).isSome = _
    rw [record]; cases ready t n <;> rfl
  | succ m ih =>
    rcases x with ⟨a,b⟩
    change sensor n m (run ((n+m)+1) (a,b) t).2.1 = _
    rw [branch]; exact ih a

theorem flips (r t : ℕ) : ready (t+2^r) (2^r) = !ready t (2^r) := by
  rw [block,ite_eq_right (lt_irrefl _),Nat.sub_self]
  have a : ready t 0 = true := by simp [ready]
  rw [a]; cases ready t (2^r) <;> rfl

theorem digit (r t : ℕ) : ready t (2^r) = decide ((t / 2^r) % 2 = 1) := by
  have a (q s : ℕ) (l : s < 2^r) :
      ready (s+2^r*q) (2^r) = decide (q % 2 = 1) := by
    induction q with
    | zero => simp [ready,Nat.choose_eq_zero_of_lt l]
    | succ q ih =>
      rw [Nat.mul_succ,← Nat.add_assoc,flips,ih]
      by_cases h : q % 2 = 1 <;> simp [h] <;> omega
  have e := a (t/2^r) (t%2^r) (Nat.mod_lt _ (by positivity))
  rw [Nat.mod_add_div] at e
  exact e

theorem clock_bit (r m : ℕ) (x : Word (2^r+m)) (t : ℕ) :
    sensor (2^r) m (run (2^r+m) x t) = decide ((t / 2^r) % 2 = 1) :=
  (sense _ _ _ _).trans (digit r t)

theorem same_record (n : ℕ) (x y : Word n) (e : parity n x = parity n y) (t : ℕ) :
    root n (run n x t) = root n (run n y t) := by rw [record,record,e]

end DeepThought.BranchTime
