import KickImage
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Ring

/-! At a known period p, a gap t has exactly the same response image
as gcd(t,p). This argument does not assume a minimal period. -/
namespace DeepThought.KickPeriod
open Function KickFlow KickImage ArrayClock ArraySampling
variable {n : ℕ}

theorem multiple {G : Type*} [Group G] (e : G) (p t : ℕ) (hp : 0 < p) (per : e^p = 1) :
    ∃ k : ℕ, e^(t.gcd p) = e^(t*k) := by
  let a := t.gcdA p
  let k := (a % (p:ℤ)).toNat
  have ek : (k:ℤ) = a % (p:ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg a (by omega))
  have h : (↑(t.gcd p) : ℤ) = ↑(t*k) + (p:ℤ) * (t.gcdB p + t * (a / (p:ℤ))) := by
    rw [Nat.gcd_eq_gcd_ab,Nat.cast_mul,ek,Int.emod_def]
    unfold a
    ring
  refine ⟨k,?_⟩
  rw [← zpow_natCast,h,zpow_add,zpow_mul,zpow_natCast,zpow_natCast,per,one_zpow,mul_one]

theorem reduce (d : Equiv.Perm (Fin n)) (p t : ℕ) (hp : 0 < p)
    (per : ∀ x, run d p x = x) :
    Set.range (response d t) = Set.range (response d (t.gcd p)) := by
  have e : (ArrayClock.round d)^p = 1 := by
    apply Equiv.ext
    intro x
    apply (coords n).injective
    rw [Equiv.Perm.coe_pow,physical,per]
    rfl
  obtain ⟨k,hk⟩ := multiple _ p t hp e
  refine Set.Subset.antisymm (nested d (Nat.gcd_dvd_left t p)) ?_
  have eq : run d (t.gcd p) = run d (t*k) := by
    funext x
    obtain ⟨x,rfl⟩ := (coords n).surjective x
    rw [← physical,← physical,← Equiv.Perm.coe_pow,← Equiv.Perm.coe_pow,hk]
  unfold response
  rw [eq]
  exact nested d (dvd_mul_right _ _)

theorem conjugate (d : Equiv.Perm (Fin n)) (m t : ℕ) (x : State n) :
    encode d m ((round d)^[2^m*t] x) = (round (d^(2^m)))^[t] (encode d m x) := by
  induction m generalizing d x with
  | zero => simp [encode]
  | succ m ih =>
    rw [pow_succ' (2:ℕ) m,mul_assoc,pow_mul,show d^2 = d*d by rw [pow_two]]
    change encode (d*d) m (shear d _) = _
    rw [sampled,ih]
    rfl

theorem period (d : Equiv.Perm (Fin n)) (m : ℕ) (close : d^(2^m) = 1) (x : Pair n) :
    run d (3*2^m) x = x := by
  obtain ⟨y,rfl⟩ := (coords n).surjective x
  rw [mul_comm,← physical]
  apply congrArg
  apply (encode d m).injective
  rw [conjugate,close]
  generalize encode d m y = z
  apply same <;> intro j
  · change (z j 1 ^^ (z j 0 ^^ z j 1)) = z j 0
    cases z j 0 <;> cases z j 1 <;> rfl
  · change ((z j 0 ^^ z j 1) ^^ (z j 1 ^^ (z j 0 ^^ z j 1))) = z j 1
    cases z j 0 <;> cases z j 1 <;> rfl

end DeepThought.KickPeriod
