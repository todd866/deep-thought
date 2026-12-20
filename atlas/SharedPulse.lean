import ParityMajority
namespace DeepThought.SharedPulse
open ParityMajority

theorem flip (m p : ℕ) (hp : p < 2) (z : RingState m) :
    decode m (1-p) z = !(decode m p z) := by
  have hz : z.val%2 = 0 ∨ z.val%2 = 1 := by omega
  have ht : p = 0 ∨ p = 1 := by omega
  rcases ht with rfl|rfl <;> rcases hz with h|h <;> simp [decode,h]

theorem relative (m : ℕ) (x y : List Bool) (sync : x.length = y.length)
    (cap : x.length ≤ 2*m+1) (a b : Bool)
    (hx : x.count (!a) < x.count a) (hy : y.count (!b) < y.count b) :
    (decode m 0 (phase m x) = decode m 0 (phase m y)) ↔ a = b := by
  have u : decode m (x.length%2) (phase m x) = a := (attained m).2.2 x cap a hx
  have v : decode m (y.length%2) (phase m y) = b :=
    (attained m).2.2 y (by omega) b hy
  rw [← sync] at v
  rw [← u,← v]
  rcases show x.length%2 = 0 ∨ x.length%2 = 1 by omega with h|h
  · rw [h]
  · rw [h,show 1 = 1-(0:ℕ) by decide,flip _ _ (by decide),flip _ _ (by decide)]
    simp

theorem sharedSaving (N d : ℕ) (h : 5 ≤ N) (k : 2 ≤ d) :
    2*(N+2)^d < (2*N+1)^d := by
  induction d, k using Nat.le_induction with
  | base => nlinarith [Nat.mul_le_mul_left N h]
  | succ d _ ih =>
    rw [pow_succ,pow_succ,← mul_assoc]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ih (by omega))
      (Nat.mul_le_mul_left _ (by omega))
end DeepThought.SharedPulse
