import Mathlib
namespace DeepThought.LockDiscrepancy

def upper (s : ℕ → ℤ) (b : ℤ) : Prop := ∃ N, ∀ n ≥ N, s n ≤ b

theorem least (s : ℕ → ℤ) (l u : ℤ) (h : ∀ n, l ≤ s n ∧ s n ≤ u) :
    ∃ b, IsLeast {a | upper s a} b := by
  have ne : {a | upper s a}.Nonempty := ⟨u, 0, fun n _ => (h n).2⟩
  have bd : BddBelow {a | upper s a} := by
    refine ⟨l, ?_⟩
    rintro a ⟨n,hn⟩
    exact (h n).1.trans (hn n le_rfl)
  exact ⟨_, Int.csInf_mem ne bd, fun _ ha => csInf_le bd ha⟩

theorem translate (s t : ℕ → ℤ) (c b : ℤ) (h : ∀ n, s (n+1) = c + t n) :
    upper s (c+b) ↔ upper t b := by
  constructor
  · rintro ⟨N,hn⟩
    refine ⟨N, fun n he => ?_⟩
    have z := hn (n+1) (by omega)
    rw [h] at z
    omega
  · rintro ⟨N,hn⟩
    refine ⟨N+1, ?_⟩
    rintro (_|n) he
    · omega
    rw [h]
    exact add_le_add_right (hn n (by omega)) c

theorem shift (s t : ℕ → ℤ) (c a b : ℤ) (h : ∀ n, s (n+1) = c + t n)
    (ha : IsLeast {i | upper s i} a) (hb : IsLeast {i | upper t i} b) :
    a = c+b := by
  have x := ha.2 ((translate s t c b h).mpr hb.1)
  have y := hb.2 ((translate s t c (a-c) h).mp (by
    rw [show c+(a-c) = a by ring]
    exact ha.1))
  omega

theorem phase (a b p q z : ℤ) (h : a = p-q*z+b) :
    (-b) % q = (-a+p) % q := by
  rw [h, show -(p-q*z+b)+p = -b + z*q by ring]
  simp

theorem markerVariance (e : ℝ) :
    (-1:ℝ)*e + 0*(1-2*e) + 1*e = 0 ∧
    (-1:ℝ)^2*e + 0^2*(1-2*e) + 1^2*e = 2*e := by
  constructor <;> ring
end DeepThought.LockDiscrepancy
