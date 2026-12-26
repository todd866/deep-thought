import Mathlib
namespace DeepThought.ArrowRepair

def distance : List Bool → List Bool → Nat
  | a :: as, b :: bs => (if a = b then 0 else 1) + distance as bs
  | [], bs => bs.length
  | as, [] => as.length

theorem triangle (a b c : List Bool) (hab : a.length = b.length)
    (hbc : b.length = c.length) :
    distance a c ≤ distance a b + distance b c := by
  induction a generalizing b c with
  | nil => simp only [distance] ; omega
  | cons x xs ih =>
    cases b with
    | nil => simp at hab
    | cons y ys =>
      cases c with
      | nil => simp at hbc
      | cons z zs =>
        simp only [List.length_cons, Nat.succ.injEq] at hab hbc
        have h := ih ys zs hab hbc
        cases x <;> cases y <;> cases z <;> simp [distance] <;> omega

def tailBits := [true,false,true,true,true,false,false,false,true,false]
def block (b : Bool) := b :: tailBits
def clips (b : Bool) := (List.range 11).map fun i =>
  ((tailBits ++ block b).drop i).take 10
def allowed := (clips false ++ clips true).eraseDups

theorem returns (b : Bool) :
    (tailBits ++ block b).drop 11 = tailBits ∧ (block b).head? = some b := by
  cases b <;> decide

set_option maxHeartbeats 5000000 in
theorem separated : allowed.length = 21 ∧
    allowed.all (fun a => allowed.all (fun b => decide (3 ≤ distance a b.reverse))) = true := by
  decide

theorem repair (a b y : List Bool) (ha : a ∈ allowed) (hb : b ∈ allowed)
    (hay : a.length = y.length) (hyb : y.length = b.length)
    (he : distance a y ≤ 1) : 1 < distance y b.reverse := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp separated.2 a ha) b hb
  simp only [decide_eq_true_eq] at h
  have t := triangle a y b.reverse hay (by simpa using hyb)
  omega
end DeepThought.ArrowRepair
