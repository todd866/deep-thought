import LoopPreference
namespace DeepThought.LoopSharing
open DeepThought.LoopPreference

-- Repeated factors on the same phase pair multiply before summation.
def strength (q r : Nat) := (q+1)^r-1

theorem samePhases (q r : Nat) (x s t : Bool) :
    weight q x s t ^ r = weight (strength q r) x s t := by
  have h : 0 < (q+1)^r := Nat.pow_pos (by omega)
  unfold weight strength
  split
  · omega
  · simp

private theorem lower (y d r : Nat) :
    (y+r*d)*y^r ≤ y*(y+d)^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h := Nat.mul_le_mul_right (y+d) ih
    have a : 0 ≤ r*d*d*y^r := Nat.zero_le _
    rw [Nat.pow_succ,Nat.pow_succ]
    grind

private theorem upper (y d r : Nat) :
    (y+d)*(y+d)^r ≤ (y+d)*y^r+r*d*(y+d)^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h := Nat.mul_le_mul_right (y+d) ih
    have a := Nat.mul_le_mul_left ((y+d)*d)
      (Nat.pow_le_pow_left (show y ≤ y+d by omega) r)
    rw [Nat.pow_succ,Nat.pow_succ]
    grind

-- Shared phases give normalized parity bias (w-1)^n/(w+1)^n, w=(q+1)^r.
theorem sharedNeeds (y n : Nat) (hy : 0 < y)
    (hit : (y+2)^n ≤ 2*y^n) : 2*n ≤ y := by
  have h := Nat.le_trans (lower y 2 n) (Nat.mul_le_mul_left y hit)
  have u : (y+n*2)*y^n ≤ (2*y)*y^n := by grind
  have := Nat.le_of_mul_le_mul_right u (Nat.pow_pos hy)
  omega

theorem sharedEnough (y n : Nat) (hy : 0 < y) (big : 4*n ≤ y+2) :
    (y+2)^n ≤ 2*y^n := by
  have h := upper y 2 n
  have g := Nat.mul_le_mul_right ((y+2)^n) big
  apply Nat.le_of_mul_le_mul_right (c:=y+2) _ (by omega)
  grind

-- Independent sums multiply after summation. The two weights are z+2B and z.
theorem separateNeeds (z B r : Nat) (pos : 0 < z)
    (hit : 3*z^r ≤ (z+2*B)^r) : z+2*B ≤ 3*r*B := by
  have h := upper z (2*B) r
  have g := Nat.mul_le_mul_left (z+2*B) hit
  apply Nat.le_of_mul_le_mul_right (c:=(z+2*B)^r) _ (Nat.pow_pos (by omega))
  grind

theorem separateEnough (z B r : Nat) (pos : 0 < z) (big : z ≤ r*B) :
    3*z^r ≤ (z+2*B)^r := by
  have h := lower z (2*B) r
  have g := Nat.mul_le_mul_right (z^r) big
  apply Nat.le_of_mul_le_mul_right (c:=z) _ pos
  grind

theorem sharedThreshold (q r : Nat) (x y : List Bool)
    (len : y.length = x.length) (ev : parity x = false) (od : parity y = true)
    (pos : 0 < strength q r) :
    let hit := 3*loop (strength q r) y ≤ loop (strength q r) x
    (hit → 2*x.length ≤ strength q r) ∧
    (4*x.length ≤ strength q r+2 → hit) := by
  have a := partition (strength q r) x
  have b := partition (strength q r) y
  simp only [ev,od,len,Bool.false_eq_true,if_false,if_true] at a b
  constructor
  · intro h
    exact sharedNeeds _ _ pos (by omega)
  · intro h
    have := sharedEnough _ _ pos h
    omega

theorem separateThreshold (q r : Nat) (x y : List Bool)
    (len : y.length = x.length) (ev : parity x = false) (od : parity y = true)
    (n : 0 < x.length) :
    let hit := 3*(loop q y)^r ≤ (loop q x)^r
    (hit → (q+2)^x.length + q^x.length ≤ 3*r*q^x.length) ∧
    ((q+2)^x.length ≤ (r+1)*q^x.length → hit) := by
  have a := partition q x
  have b := partition q y
  simp only [ev,od,len,Bool.false_eq_true,if_false,if_true] at a b
  have pos : 0 < loop q y := by
    have lt : q^x.length < (q+2)^x.length := by
      apply Nat.lt_of_not_ge
      intro ge
      have := (Nat.pow_le_pow_iff_left (n:=x.length) (by omega)).mp ge
      omega
    omega
  have e : loop q x = loop q y + 2*q^x.length := by omega
  dsimp only
  rw [e]
  constructor
  · intro h
    have := separateNeeds _ _ _ pos h
    omega
  · intro h
    rw [Nat.add_mul,Nat.one_mul] at h
    exact separateEnough _ _ _ pos (by omega)
end DeepThought.LoopSharing
