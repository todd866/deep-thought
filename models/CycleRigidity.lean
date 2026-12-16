import TwistRecord
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Separation.Connected

/-! A continuous family of phases satisfying a signed return law takes
values among finitely many roots of unity. On a preconnected parameter
space it is constant, without any assumption of a group homomorphism. -/

namespace DeepThought.CycleRigidity
open Polynomial

private theorem constant_root {X : Type} [TopologicalSpace X] [PreconnectedSpace X]
    {n : ℕ} (hn : 0 < n) (z : X → Circle) (hc : Continuous z)
    (h : ∀ t, z t ^ n = 1) (x y : X) : z x = z y := by
  let f : X → ℂ := fun t => z t
  have connected : IsPreconnected (Set.range f) :=
    isPreconnected_range (continuous_subtype_val.comp hc)
  have finite : (Set.range f).Finite := by
    apply (nthRootsFinset n (1 : ℂ)).finite_toSet.subset
    rintro _ ⟨t, rfl⟩
    exact (mem_nthRootsFinset hn (1 : ℂ)).mpr (congrArg (fun v : Circle => (v : ℂ)) (h t))
  have single : (Set.range f).Subsingleton :=
    Set.not_nontrivial_iff.mp fun ne => connected.infinite_of_nontrivial ne finite
  exact Circle.ext (single (Set.mem_range_self x) (Set.mem_range_self y))

/-- The two signs give orders dividing 2^p − 1 and 2^p + 1 respectively. -/
theorem constant {X : Type} [TopologicalSpace X] [PreconnectedSpace X] {p : ℕ}
    (hp : 2 < p) (b : Bool) (z : X → Circle) (hc : Continuous z)
    (h : ∀ x, z x ^ (2 ^ p : ℕ) = (if b then z x else (z x)⁻¹))
    (x y : X) : z x = z y := by
  cases b
  · refine constant_root (n := 2 ^ p + 1) (Nat.succ_pos _) z hc ?_ x y
    intro t
    rw [pow_succ, h]
    simp
  · have big : 1 < (2 : ℕ) ^ p := one_lt_pow₀ (by decide) (by omega)
    refine constant_root (n := 2 ^ p - 1) (by omega) z hc ?_ x y
    intro t
    apply mul_right_cancel (b := z t)
    rw [one_mul, ← pow_succ, Nat.sub_add_cancel big.le, h]
    rfl

end DeepThought.CycleRigidity
