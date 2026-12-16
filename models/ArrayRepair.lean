import ArraySampling
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Ring

/-! On one n-cycle, partition the 2n observations between gcd(n, 2^m)
consecutive sensors. This repairs the ambiguity of a single slow sensor. -/
namespace DeepThought.ArrayRepair
open Function ArrayTrace ArrayClock ArraySampling Equiv.Perm
variable {n : ℕ}

/-- A step of s splits a length-n cycle into gcd(n,s) cycles. The first
gcd(n,s) sites form a transversal. -/
theorem cover (d : Equiv.Perm (Fin n)) (i : Fin n) (len : minimalPeriod d i = n)
    (s k : ℕ) (hs : 0 < s) :
    ∃ r : Fin (n.gcd s), (d^s).SameCycle (d^[r.val] i) (d^[k] i) := by
  let g := n.gcd s
  let r := k % g
  let q : ℤ := ↑(k/g)
  have h : (k:ℤ) = (s:ℤ) * (n.gcdB s * q) + (r:ℤ) + (n:ℤ) * (n.gcdA s * q) := by
    have e := congrArg (fun v : ℕ => (v : ℤ)) (Nat.mod_add_div k g)
    rw [Nat.cast_add, Nat.cast_mul, show (g:ℤ) = _ from Nat.gcd_eq_gcd_ab n s] at e
    unfold r q
    exact e.symm.trans (by ring)
  have fixes : (d^n) i = i := by
    have per : d^[minimalPeriod d i] i = i := isPeriodicPt_minimalPeriod d i
    rw [len] at per
    exact per
  have e := zpow_apply_eq_self_of_apply_eq_self fixes (n.gcdA s * q)
  refine ⟨⟨r,Nat.mod_lt _ (Nat.gcd_pos_of_pos_right _ hs)⟩,n.gcdB s * q,?_⟩
  change ((d^s) ^ (n.gcdB s * q)) (d^[r] i) = d^[k] i
  rw [← Equiv.Perm.coe_pow d k, ← zpow_natCast d k, h, zpow_add, mul_apply, zpow_mul d (n:ℤ),
    zpow_natCast,e,zpow_add,mul_apply,zpow_mul d (s:ℤ),zpow_natCast,zpow_natCast,
    Equiv.Perm.coe_pow d r]

def panel (d : Equiv.Perm (Fin n)) (i : Fin n) (m : ℕ) (x : State n)
    (r : Fin (n.gcd (2^m))) : Fin (2 * (n / n.gcd (2^m))) → Bool :=
  samples d (d^[r.val] i) m _ x

theorem repair (d : Equiv.Perm (Fin n)) (i : Fin n) (len : minimalPeriod d i = n) (m : ℕ) :
    Bijective (panel d i m) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro x y eq
    apply (encode d m).injective
    funext j
    have onto : Surjective (fun k : Fin (minimalPeriod d i) => d^[k.val] i) := by
      apply ((Fintype.bijective_iff_injective_and_card _).mpr ?_).2
      refine ⟨fun a b e => Fin.ext ((iterate_eq_iterate_iff_of_lt_minimalPeriod
        a.isLt b.isLt).mp e),?_⟩
      simp [len]
    obtain ⟨k,rfl⟩ := onto j
    obtain ⟨r,hr⟩ := cover d i len (2^m) k.val (by simp)
    have per := (minimalPeriod_apply_iterate (d.injective.mem_periodicPts i) r.val).trans len
    exact ((ArraySampling.exact d (d^[r.val] i) m (2 * (n / n.gcd (2^m)))
      (by rw [per]) x y).mp (congrFun eq r)) _ hr
  · rw [ArrayWindow.size,Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,
      Fintype.card_fin,← pow_mul, mul_assoc, Nat.div_mul_cancel (Nat.gcd_dvd_left n _)]

end DeepThought.ArrayRepair
