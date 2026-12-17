import Mathlib.Tactic.NoncommRing

/-! Weighted axes in an arbitrary ring. The quantum argument supplies a
reflection at each suffix and a shift preserving zero anticommutators. -/
namespace DeepThought.SquareClifford

variable {R : Type} [Ring R]

def cross (a b : R) := a*b + b*a

def segment (a : Nat → R) (start : Nat) : Nat → R
  | 0 => 0
  | n+1 => segment a start n + a (start+n)

theorem reflection (x y : R) (h : (x+y)^2 = (-x+y)^2)
    (cancel : ∀ z : R, z+z = 0 → z = 0) : cross x y = 0 := by
  apply cancel
  calc
    cross x y + cross x y = (x+y)^2 - (-x+y)^2 := by
      unfold cross
      noncomm_ring
    _ = 0 := sub_eq_zero.mpr h

theorem segment_zero (a : Nat → R) (x : R) (s n : Nat)
    (h : ∀ k < n, cross x (a (s+k)) = 0) :
    cross x (segment a s n) = 0 := by
  induction n with
  | zero => simp [cross, segment]
  | succ n ih =>
    have he := ih (fun k hk => h k (by omega))
    rw [segment]
    calc
      cross x (segment a s n + a (s+n)) =
          cross x (segment a s n) + cross x (a (s+n)) := by
        unfold cross
        noncomm_ring
      _ = 0 := by rw [he, h n (by omega), add_zero]

theorem rigidity (a : Nat → R) (N : Nat)
    (suffix : ∀ i < N, cross (a i) (segment a (i+1) (N-(i+1))) = 0)
    (shift : ∀ i j, i < j → j+1 < N →
      cross (a (i+1)) (a (j+1)) = 0 → cross (a i) (a j) = 0)
    (i j : Nat) (hij : i < j) (hj : j < N) : cross (a i) (a j) = 0 := by
  suffices ∀ n s : Nat, s+n+1 = N →
      ∀ t, s < t → t < N → cross (a s) (a t) = 0 from
    this (N-(i+1)) i (by omega) j hij hj
  intro n
  induction n with
  | zero => intro s hs t ht hu; omega
  | succ n ih =>
    intro s hs t ht hu
    have prev : ∀ r, s < r → r+1 < N → cross (a s) (a r) = 0 := by
      intro r hr hN
      exact shift s r hr hN (ih (s+1) (by omega) (r+1) (by omega) hN)
    by_cases h : t+1 < N
    · exact prev t ht h
    have hz := segment_zero a (a s) (s+1) n
      (fun k hk => prev (s+1+k) (by omega) (by omega))
    have hall := suffix s (by omega)
    rw [show N-(s+1) = n+1 by omega, segment, show s+1+n = t by omega] at hall
    calc
      cross (a s) (a t) =
          cross (a s) (segment a (s+1) n + a t) - cross (a s) (segment a (s+1) n) := by
        unfold cross
        noncomm_ring
      _ = 0 := by rw [hall, hz, sub_zero]

end DeepThought.SquareClifford
