import LoopPreference
namespace DeepThought.LoopSwitch
open DeepThought.LoopPreference

-- Gradient disagreement is the change of the relative phase.
def localSum (q : Nat) (shared g h : Bool) :=
  weight q false false g * weight q false false (if shared then g else h) +
  weight q true false g * weight q true false (if shared then g else h)

def D (q : Nat) := 2*(q+1)
def C (q : Nat) := D q + q*q

theorem eliminate (q : Nat) (shared s t d e : Bool) :
    localSum q shared (s ^^ t) ((s ^^ d) ^^ (t ^^ e)) =
      if shared || (d == e) then C q else D q := by
  cases shared <;> cases s <;> cases t <;> cases d <;> cases e <;>
    simp [localSum,weight,C,D] <;> grind

-- A symmetric binary transfer matrix with off-diagonal entry u
-- and diagonal entry u+v. Its two eigenvalues are 2u+v and v.
structure Edge where
  u : Nat
  v : Nat

def mass (x : Edge) := 2*x.u+x.v

def paths : List Edge → Bool → Nat
  | [], b => if b then 0 else 1
  | x::xs,b => (x.u+x.v)*paths xs b + x.u*paths xs (!b)

def ring (xs : List Edge) := 2*paths xs false

theorem modes (xs : List Edge) :
    paths xs false + paths xs true = (xs.map mass).prod ∧
    paths xs false = paths xs true + (xs.map Edge.v).prod := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    obtain ⟨a,b⟩ := ih
    simp only [paths,List.map_cons,List.prod_cons,← a,mass,Bool.not_false,Bool.not_true]
    constructor <;> grind

theorem closure (xs : List Edge) :
    ring xs = (xs.map mass).prod + (xs.map Edge.v).prod := by
  have h := modes xs
  unfold ring
  omega

def share (q a : Nat) : Edge := ⟨a*C q,0⟩
def apart (q b : Nat) : Edge := ⟨b*D q,b*(q*q)⟩
def mixed (q a b : Nat) : Edge := ⟨a*C q+b*D q,b*(q*q)⟩

theorem sumSwitch (q a b : Nat) (xs : List Edge) :
    ring (mixed q a b :: xs) =
    ring (share q a :: xs) + ring (apart q b :: xs) := by
  simp only [closure,List.map_cons,List.prod_cons,mass,share,apart,mixed]
  grind

def S (q a : Nat) := 2*a*C q
def T (q b : Nat) := b*(C q+D q)
def V (q b : Nat) := b*(q*q)

theorem totals (q a b n : Nat) :
    let xs := List.replicate n (mixed q a b)
    ring (share q a :: xs) = S q a * (S q a+T q b)^n ∧
    ring (apart q b :: xs) = T q b * (S q a+T q b)^n + V q b * (V q b)^n := by
  have e : mass (mixed q a b) = S q a+T q b := by
    unfold mass mixed S T C; grind
  have f : mass (apart q b) = T q b := by unfold mass apart T C; grind
  have g : mass (share q a) = S q a := by unfold mass share S; grind
  simp [closure,List.map_replicate,e,f,g,
    show (share q a).v = 0 from rfl,show (apart q b).v = V q b from rfl,
    show (mixed q a b).v = V q b from rfl]

-- n other edges besides the one under test.
def Wins (q a b n : Nat) :=
  let xs := List.replicate n (mixed q a b)
  ring (apart q b :: xs) < ring (share q a :: xs)

theorem criterion (q a b n : Nat) :
    Wins q a b n ↔ T q b * (S q a+T q b)^n + V q b * (V q b)^n <
      S q a * (S q a+T q b)^n := by
  obtain ⟨u,v⟩ := totals q a b n
  unfold Wins
  dsimp only
  rw [u,v]

theorem tooCostly (q a b n : Nat) (h : S q a ≤ T q b) : ¬ Wins q a b n := by
  rw [criterion]
  have := Nat.mul_le_mul_right ((S q a+T q b)^n) h
  omega

theorem persists (q a b n : Nat) (h : Wins q a b n) : Wins q a b (n+1) := by
  rw [criterion] at h ⊢
  let m := S q a+T q b
  have le : V q b ≤ m := by
    unfold m V S T C
    rw [Nat.mul_add b,Nat.mul_add b]
    omega
  have pos : 0 < m := by
    by_cases e : m = 0
    · have f : S q a = 0 := by unfold m at e; omega
      rw [f,Nat.zero_mul] at h; omega
    omega
  have u := Nat.mul_lt_mul_of_pos_right h pos
  have v := Nat.mul_le_mul_left (V q b * (V q b)^n) le
  rw [Nat.pow_succ,Nat.pow_succ]
  unfold m at *
  grind

theorem freeSharing (q n : Nat) (pos : 0 < q) : Wins q 1 1 (n+1) := by
  induction n with
  | zero =>
    rw [criterion]
    have h : 0 < q*q := Nat.mul_pos pos pos
    have a := Nat.mul_pos h (show 0 < D q by unfold D; omega)
    have b := Nat.mul_pos h h
    simp only [S,T,V,C,Nat.pow_one]
    grind
  | succ n ih => exact persists _ _ _ _ ih

theorem crossover (n : Nat) : Wins 8 2 3 n ↔ 2 ≤ n := by
  induction n with
  | zero => rw [criterion]; decide
  | succ n ih =>
    cases n with
    | zero => rw [criterion]; decide
    | succ n =>
      constructor
      · intro; omega
      · intro
        cases n with
        | zero => rw [criterion]; decide
        | succ n => exact persists _ _ _ _ (ih.mpr (by omega))

-- With any one other switch already shared, the closing correction vanishes.
theorem alreadyShared (q a b : Nat) (xs : List Edge) :
    ring (share q a :: share q a :: xs) * T q b =
      ring (apart q b :: share q a :: xs) * S q a := by
  simp only [closure,List.map_cons,List.prod_cons,share,apart,mass,S,T,C]
  grind
end DeepThought.LoopSwitch
