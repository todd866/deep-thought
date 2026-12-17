import Std

/-! Integer numerators in common units. Inputs to the first decoder
are centred scores 4p - 2. Its outputs are twice the overlap coordinates. -/
namespace DeepThought.SquareScan

inductive Mask where
  | one | two | three

structure Four where
  a : Int
  b : Int
  c : Int
  d : Int

def encode (m : Mask) (x : Four) : Four :=
  match m with
  | .one => ⟨x.a+x.c, x.a-x.c, x.d-x.b, -x.b-x.d⟩
  | .two => ⟨x.a+x.c, x.d-x.b, x.a-x.c, -x.b-x.d⟩
  | .three => ⟨x.a+x.c, x.b-x.d, x.b+x.d, x.c-x.a⟩

def decode (m : Mask) (y : Four) : Four :=
  match m with
  | .one => ⟨y.a+y.b, -y.c-y.d, y.a-y.b, y.c-y.d⟩
  | .two => ⟨y.a+y.c, -y.b-y.d, y.a-y.c, y.b-y.d⟩
  | .three => ⟨y.a-y.d, y.b+y.c, y.a+y.d, y.c-y.b⟩

def twice (x : Four) : Four := ⟨2*x.a, 2*x.b, 2*x.c, 2*x.d⟩

def near (e : Int) (x y : Four) : Prop :=
  (-e ≤ x.a-y.a ∧ x.a-y.a ≤ e) ∧ (-e ≤ x.b-y.b ∧ x.b-y.b ≤ e) ∧
  (-e ≤ x.c-y.c ∧ x.c-y.c ≤ e) ∧ (-e ≤ x.d-y.d ∧ x.d-y.d ≤ e)

theorem inverse (m : Mask) (x : Four) : decode m (encode m x) = twice x := by
  cases m <;> simp only [decode, encode, twice, Four.mk.injEq] <;> omega

theorem stable (m : Mask) (x y : Four) (e : Int)
    (h : near (4*e) y (encode m x)) : near (8*e) (decode m y) (twice x) := by
  rw [← inverse m x]
  generalize encode m x = z at *
  cases m <;> simp only [near, decode] at * <;> omega

/-- For each edge the second projection is c/5 times the real part
minus s/5 times the imaginary part. -/
theorem replyUnique (r i j c s t : Int) (hs : 0 < s)
    (h : 5*t = c*r-s*i) (k : 5*t = c*r-s*j) : i = j := by
  have eq : s*i = s*j := by omega
  exact Int.eq_of_mul_eq_mul_left (by omega : s ≠ 0) eq

end DeepThought.SquareScan
