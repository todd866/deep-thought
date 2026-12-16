import CycleDrive
import CycleOrders
import Mathlib.Data.Nat.Prime.Infinite

/-! The prime lengths keep the order tests for different rings independent.
The same sequence of lengths is used for every choice of signs. -/
namespace DeepThought.CycleTower
open Real CycleBlock CycleDrive
noncomputable section

private def primeAt (n : ℕ) := Classical.choose (Nat.exists_infinite_primes n)
private lemma primeAt_spec (n : ℕ) : n ≤ primeAt n ∧ (primeAt n).Prime :=
  Classical.choose_spec (Nat.exists_infinite_primes n)

def length : ℕ → ℕ
  | 0 => 3
  | j+1 => primeAt (length j + 1)

theorem increasing : StrictMono length :=
  strictMono_nat_of_lt_succ fun j => by rw [length]; exact (primeAt_spec _).1

theorem prime_length (j : ℕ) : (length j).Prime := by
  cases j with
  | zero => decide
  | succ j => rw [length]; exact (primeAt_spec _).2

theorem large (j : ℕ) : 2 < length j :=
  lt_of_lt_of_le (by decide : 2 < length 0) (increasing.monotone (Nat.zero_le _))

def width (j : ℕ) : ℕ := length j - 1

theorem size (j : ℕ) : width j + 1 = length j := by
  have := large j
  unfold width
  omega

abbrev State := (j : ℕ) → Fin (width j + 1) → Circle
abbrev Input := (j : ℕ) → Fin (width j + 1) → ℝ
abbrev Bits := ℕ → Bool

def response (b : Bits) (z : State) : State := fun j => seam (width j) (b j) (z j)
def evolve (b : Bits) (y : Input) (t : ℝ) (u : State) : State :=
  fun j => drive (b j) (y j) t (u j)

theorem continuous_response (b : Bits) : Continuous (response b) :=
  continuous_pi fun j => (continuous_seam _ _).comp (continuous_apply j)

theorem response_mul (b : Bits) (z w : State) :
    response b (z*w) = response b z * response b w := by
  funext j
  exact seam_mul _ _ _ _

theorem response_one (b : Bits) : response b 1 = 1 := by
  have h := response_mul b 1 1
  rw [one_mul] at h
  exact (mul_left_cancel (h.symm.trans (mul_one _).symm))

theorem reversible (b : Bits) (y : Input) (t : ℝ) (u : State) :
    evolve b y (-t) (evolve b y t u) = u := by
  funext j
  exact reverse _ _ _ _

/-- At time one the response is exactly the multiplier of the phase flow. -/
theorem return_map (b : Bits) (y : Input) (u : State) :
    evolve b y 1 u = response b (fun j i => Circle.exp (2 * π * y j i)) * u := by
  funext j i
  simp only [evolve, drive_formula, mul_one, response, Pi.mul_apply, CycleBlock.lift]

theorem same_grid (a b : Bits) (y : (j : ℕ) → Fin (width j+1) → ℤ) (t : ℤ) :
    evolve a (fun j i => (y j i : ℝ)/2) t = evolve b (fun j i => (y j i : ℝ)/2) t := by
  funext u j
  unfold evolve
  cases a j <;> cases b j <;> simp only [half_grid]

/-- A nonidentity kernel element fixed by 2^p-th powering has order
dividing 2^p−1. The modulus need not be prime. -/
def Detect (b : Bits) (j : ℕ) : Prop :=
  ∃ z : State, z ≠ 1 ∧ response b z = 1 ∧ z ^ (2 ^ length j : ℕ) = z

theorem detect_iff (b : Bits) (j : ℕ) : Detect b j ↔ b j = true := by
  constructor
  · rintro ⟨z, nontrivial, hz, hp⟩
    by_contra neg
    apply nontrivial
    funext k i
    obtain ⟨chain, close⟩ := (kernel (b k) (z k)).mp (congrFun hz k)
    rw [show (2:ℕ)^(width k+1) = 2^length k by rw [size]] at close
    have h0 : z k 0 ^ (2 ^ length j : ℕ) = z k 0 := by
      simpa only [Pi.pow_apply] using congrFun (congrFun hp k) 0
    have trivial : z k 0 = 1 := by
      by_cases hk : b k = true
      · rw [ite_eq_left hk] at close
        have ne : length j ≠ length k := fun h => neg ((increasing.injective h).symm ▸ hk)
        exact CycleOrders.fixed (prime_length j) (prime_length k) ne h0 close
      · rw [ite_eq_right hk] at close
        exact CycleOrders.inverse (prime_length j) (prime_length k) (large j) h0 close
    rw [chain i, trivial, one_pow]
    rfl
  · intro on
    obtain ⟨x, hx, period⟩ := CycleOrders.exists_phase (large j)
    let r (k : ℕ) : Circle := if k = j then x else 1
    let z : State := fun k i => r k ^ (2 ^ i.val : ℕ)
    have start (k : ℕ) : z k 0 = r k := by simp [z]
    refine ⟨z, fun h => hx ?_, ?_, ?_⟩
    · simpa [z, r] using congrFun (congrFun h j) 0
    · funext k
      apply (kernel (b k) (z k)).mpr
      rw [start, show (2:ℕ)^(width k+1) = 2^length k by rw [size]]
      refine ⟨fun _ => rfl, ?_⟩
      by_cases eq : k = j
      · subst k
        simpa [r, on] using period
      · simp [r, eq]
    · funext k i
      have h : r k ^ (2 ^ length j : ℕ) = r k := by
        by_cases eq : k = j <;> simp [r, eq, period]
      simp only [Pi.pow_apply, z]
      rw [pow_right_comm, h]

end
end DeepThought.CycleTower
