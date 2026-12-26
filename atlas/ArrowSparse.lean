import Mathlib
namespace DeepThought.ArrowSparse

def stopAt (P B d : ℕ) := min P ((d / B + 1) * B)

theorem cover (P B d : ℕ) (hb : 0 < B) (hd : d ≤ P) :
    d ≤ stopAt P B d ∧ stopAt P B d ≤ P ∧ stopAt P B d - d ≤ B := by
  have hm := Nat.mod_lt d hb
  have he := Nat.mod_add_div d B
  unfold stopAt
  rw [Nat.add_mul, one_mul, Nat.mul_comm (d/B) B]
  omega

theorem grid (P B d : ℕ) (hb : 0 < B) :
    stopAt P B d = P ∨ ∃ j, 1 ≤ j ∧ j ≤ P/B ∧ stopAt P B d = j*B := by
  unfold stopAt
  by_cases h : P ≤ (d/B+1)*B
  · exact Or.inl (min_eq_left h)
  · exact Or.inr ⟨d/B+1, Nat.succ_pos _, (Nat.le_div_iff_mul_le hb).mpr (by omega),
      min_eq_right (by omega)⟩

theorem visible (P B d k c i : ℕ) (hb : 0 < B) (hd : d ≤ P)
    (hi : i < min k (P+c-stopAt P B d)) :
    stopAt P B d - d + i < B+k ∧ stopAt P B d + i < P+c ∧
    stopAt P B d - d + i + d = stopAt P B d + i := by
  obtain ⟨a,b,e⟩ := cover P B d hb hd
  omega

theorem largePeriod (a b P c d : ℕ) (hab : a < b) (h : b < P+c)
    (hd : P+c ≤ 2*d) (he : d ∣ b-a) : b-a = d := by
  obtain ⟨n,hn⟩ := he
  match n with
  | 0 => simp at hn; omega
  | 1 => simpa using hn
  | n+2 =>
    rw [Nat.mul_add] at hn
    omega

theorem mismatches (z o : ℕ) : 4*(z*o) ≤ (z+o)^2 := by
  nlinarith [sq_nonneg ((z : ℤ) - o)]

theorem exampleCost :
    let P := 2^100
    let B := 2^55
    let k := 12*111
    B+k+(P/B+1)*k < 10^17 ∧ P * 1024 = 2^110 := by decide
end DeepThought.ArrowSparse
