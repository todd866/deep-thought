import Std
namespace DeepThought.LoopPreference

def parity : List Bool → Bool
  | [] => false
  | x::xs => x ^^ parity xs

-- An edge x locally prefers neighbouring phases s,t with s XOR t = x.
def weight (q : Nat) (x s t : Bool) := if (s ^^ t) = x then q+1 else 1

def paths (q : Nat) : List Bool → Bool → Bool → Nat
  | [], s, t => if s = t then 1 else 0
  | x::xs, s, t => weight q x s false * paths q xs false t +
                    weight q x s true * paths q xs true t

def loop (q : Nat) (xs : List Bool) := paths q xs false false + paths q xs true true

theorem ends (q : Nat) (xs : List Bool) (t : Bool) :
    paths q xs false t + paths q xs true t = (q+2)^xs.length ∧
    paths q xs (t ^^ parity xs) t =
      paths q xs (!(t ^^ parity xs)) t + q^xs.length := by
  induction xs with
  | nil => cases t <;> simp [paths,parity]
  | cons x xs ih =>
    obtain ⟨s,d⟩ := ih
    simp only [paths,List.length_cons,parity,Nat.pow_succ,← s]
    cases x <;> cases t <;> cases e : parity xs <;>
      simp [weight,e] at d ⊢ <;> rw [d] <;> constructor <;> grind

theorem partition (q : Nat) (xs : List Bool) :
    if parity xs then loop q xs + q^xs.length = (q+2)^xs.length
    else loop q xs = (q+2)^xs.length + q^xs.length := by
  have a := ends q xs false
  have b := ends q xs true
  unfold loop
  cases e : parity xs <;> simp [e] at a b ⊢ <;> omega

theorem openChain (q : Nat) (xs : List Bool) :
    paths q xs false false + paths q xs true false +
    (paths q xs false true + paths q xs true true) = 2*(q+2)^xs.length := by
  rw [(ends q xs false).1,(ends q xs true).1]; omega

theorem join (xs ys : List Bool) : parity (xs ++ ys) = (parity xs ^^ parity ys) := by
  induction xs with
  | nil => simp [parity]
  | cons x xs ih => simp [parity,ih,Bool.xor_assoc]

theorem hidden (q : Nat) (xs ys : List Bool) :
    loop q (xs ++ false::ys) + loop q (xs ++ true::ys) =
      2*(q+2)^(xs.length+(ys.length+1)) := by
  have a := partition q (xs ++ false::ys)
  have b := partition q (xs ++ true::ys)
  rw [join,parity] at a b
  cases e : parity xs <;> cases f : parity ys <;> simp [e,f] at a b <;> omega

def predict (xs ys : List Bool) := parity xs ^^ parity ys

theorem recovery (q : Nat) (xs ys : List Bool) :
    loop q (xs ++ predict xs ys :: ys) =
      loop q (xs ++ (!predict xs ys) :: ys) + 2*q^(xs.length+(ys.length+1)) := by
  have a := partition q (xs ++ predict xs ys :: ys)
  have b := partition q (xs ++ (!predict xs ys) :: ys)
  rw [join,parity] at a b
  unfold predict at *
  cases e : parity xs <;> cases f : parity ys <;> simp [e,f] at a b ⊢ <;> omega

theorem strict (q : Nat) (hq : 0 < q) (xs ys : List Bool) :
    loop q (xs ++ (!predict xs ys) :: ys) < loop q (xs ++ predict xs ys :: ys) := by
  rw [recovery]
  have := Nat.pow_pos (n := xs.length+(ys.length+1)) hq
  omega

-- At fixed positive coupling the normalized advantage strictly shrinks.
theorem dilution (q n : Nat) (hq : 0 < q) :
    q^(n+1) * (q+2)^n < q^n * (q+2)^(n+1) := by
  have a := Nat.pow_pos (n:=n) hq
  have b := Nat.pow_pos (n:=n) (show 0 < q+2 by omega)
  have c := Nat.mul_pos a b
  rw [Nat.pow_succ,Nat.pow_succ]
  rw [Nat.mul_right_comm,← Nat.mul_assoc,Nat.mul_add (q^n*(q+2)^n)]
  omega
end DeepThought.LoopPreference
