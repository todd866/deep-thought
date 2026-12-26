import Mathlib
namespace DeepThought.TowerCount

-- Pair the two parity classes. The upper stream includes a visible true tag.
abbrev Cell := Bool × Bool
def weave {I : Type*} (side : Bool) (lo : I → Bool) (hi : I → Cell) : I → Cell × Cell :=
  fun i => if side then (hi i, (false,lo i)) else ((false,lo i), hi i)

theorem uniqueSplit {I : Type*} (s t : Bool) (a b : I → Bool) (u v : I → Cell)
    (seen : ∃ i, (u i).1 = true) (eq : weave s a u = weave t b v) :
    s = t ∧ a = b ∧ u = v := by
  obtain ⟨i,hi⟩ := seen
  have he := congrFun eq i
  cases s <;> cases t
  · simp only [true_and]
    exact ⟨funext fun j => congrArg (fun x => x.1.2) (congrFun eq j),
      funext fun j => congrArg Prod.snd (congrFun eq j)⟩
  · have z := congrArg (fun x => x.2.1) he
    simp [weave, hi] at z
  · have z := congrArg (fun x => x.1.1) he
    simp [weave, hi] at z
  · simp only [true_and]
    exact ⟨funext fun j => congrArg (fun x => x.2.2) (congrFun eq j),
      funext fun j => congrArg Prod.fst (congrFun eq j)⟩


theorem pairCount : (Finset.univ.filter (fun p : Cell × Cell =>
    p.1.1 = false ∨ p.2.1 = false)).card = 12 := by decide

def words (k : ℕ) := 3 * 2^k * ∏ i ∈ Finset.range k, (2^i+1 : ℕ)

theorem doubling (k : ℕ) : words (k+1) = 2*(2^k+1)*words k := by
  unfold words
  rw [Finset.prod_range_succ, pow_succ]
  ring

theorem ten : words 10 = 514400511971174400 := by decide

theorem exponent (k : ℕ) : 2^(k*(k+1)/2) ≤ words k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [doubling, show (k+1)*(k+1+1)/2 = k+1+k*(k+1)/2 by
      rw [show (k+1)*(k+1+1) = 2*(k+1)+k*(k+1) by ring]; omega, pow_add]
    apply Nat.mul_le_mul _ ih
    rw [pow_succ]
    omega
theorem upper (k : ℕ) : words k ≤ 3*2^(k*(k+1)/2+k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have e : (k+1)*(k+1+1) = 2*(k+1)+k*(k+1) := by ring
    rw [doubling, show (k+1)*(k+1+1)/2+(k+1) = (k+2)+(k*(k+1)/2+k) by omega,
      pow_add, mul_left_comm]
    apply Nat.mul_le_mul _ ih
    have h : 0 < (2:ℕ)^k := by positivity
    rw [pow_succ, pow_succ]
    omega
end DeepThought.TowerCount
