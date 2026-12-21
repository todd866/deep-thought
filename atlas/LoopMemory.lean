import LoopSwitch
namespace DeepThought.LoopMemory
open DeepThought.LoopSwitch

-- Rows and columns are ordered (false, true).
structure Table where
  a : Nat
  b : Nat
  c : Nat
  d : Nat

def compose (x y : Table) : Table :=
  ⟨x.a*y.a+x.b*y.c,x.a*y.b+x.b*y.d,x.c*y.a+x.d*y.c,x.c*y.b+x.d*y.d⟩

def det (x : Table) : Int := (x.a:Int)*x.d - (x.b:Int)*x.c

theorem product (x y : Table) : det (compose x y) = det x * det y := by
  simp [det,compose]; grind

def total (x : Table) := x.a+x.b+x.c+x.d
def matched (x : Table) := (x.a+x.d)*total x
def shuffled (x : Table) :=
  (x.a+x.b)*(x.a+x.c)+(x.c+x.d)*(x.b+x.d)

theorem advantage (x : Table) :
    (matched x : Int) - shuffled x = 2*det x := by
  simp [matched,shuffled,total,det]; grind

-- The first index is the stored routing decision, the second is the
-- training conflict. Scale the columns to a common denominator.
def trained (q a b : Nat) : Table :=
  let u := a*C q+b*D q
  let v := a+b
  ⟨b*u,b*D q*v,a*u,a*C q*v⟩

theorem balanced (q a b : Nat) :
    let x := trained q a b
    x.a+x.c = x.b+x.d ∧ x.c*(a+b) = a*(x.a+x.c) ∧
      x.d*(a*C q+b*D q) = a*C q*(x.b+x.d) := by
  simp only [trained]
  constructor
  · grind
  · constructor <;> grind

theorem imprint (q a b : Nat) :
    det (trained q a b) =
      ((a*b*(a+b)*(a*C q+b*D q)*(q*q) : Nat) : Int) := by
  simp [trained,det,C]; grind

def after : Table → List Table → Table
  | x, [] => x
  | x, y::ys => after (compose x y) ys

theorem retention (x : Table) (ys : List Table) :
    det (after x ys) = det x * (ys.map det).prod := by
  induction ys generalizing x with
  | nil => simp [after]
  | cons y ys ih => simp only [after,ih,product,List.map_cons,List.prod_cons,Int.mul_assoc]

def flip (keep change : Nat) : Table := ⟨keep,change,change,keep⟩

theorem localNoise (q a b keep change n : Nat) :
    let z := after (trained q a b) (List.replicate n (flip keep change))
    (matched z : Int) - shuffled z =
      2*det (trained q a b)*(((keep:Int)-change)*(keep+change))^n := by
  have h : det (flip keep change) = ((keep:Int)-change)*(keep+change) := by
    simp [det,flip]; grind
  simp [advantage,retention,List.map_replicate,h,Int.mul_assoc]

theorem mass (x : Table) (keep change n : Nat) :
    total (after x (List.replicate n (flip keep change))) =
      total x * (keep+change)^n := by
  induction n generalizing x with
  | zero => simp [after]
  | succ n ih =>
    rw [List.replicate_succ,after,ih,Nat.pow_succ]
    unfold compose total flip
    grind

-- These compare geometric mean conditional partition weights, in which
-- the common factors of the identical trials cancel.
abbrev beatsShared (q a b : Nat) (x : Table) :=
  (b*C q)^x.a * (b*D q)^x.b > (a*C q)^(x.a+x.b)

abbrev beatsApart (q a b : Nat) (x : Table) :=
  (a*C q)^(x.c+x.d) > (b*C q)^x.c * (b*D q)^x.d

set_option exponentiation.threshold 50000 in
theorem energyExample :
    let x := compose (trained 8 1 2) (flip 9 1)
    beatsShared 8 1 2 x ∧ beatsApart 8 1 2 x ∧
      100*(x.a+x.d) > 64*total x := by decide +kernel

set_option exponentiation.threshold 50000 in
theorem accuracyCanMislead :
    let x := compose (trained 8 2 3) (flip 9 1)
    ¬ beatsShared 8 2 3 x ∧ 100*(x.a+x.d) > 64*total x := by decide +kernel

theorem forget (x : Table) (m : Nat) :
    matched (compose x (flip m m)) = shuffled (compose x (flip m m)) := by
  have h := advantage (compose x (flip m m))
  rw [product,show det (flip m m) = 0 by simp [det,flip]] at h
  omega
end DeepThought.LoopMemory
