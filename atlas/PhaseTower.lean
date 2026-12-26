import Mathlib
namespace DeepThought.PhaseTower

def upper (s : ℕ → ℝ) : Set ℝ := {b | ∃ N, ∀ n ≥ N, s n ≤ b}

theorem bounded (s : ℕ → ℝ) (l u : ℝ) (h : ∀ n, l ≤ s n ∧ s n ≤ u) :
    (upper s).Nonempty ∧ BddBelow (upper s) := by
  refine ⟨⟨u, 0, fun n _ => (h n).2⟩, l, ?_⟩
  rintro a ⟨n,hn⟩
  exact (h n).1.trans (hn n le_rfl)

theorem translate (s t : ℕ → ℝ) (c b : ℝ) (h : ∀ n, s (n+1) = c + t n) :
    c+b ∈ upper s ↔ b ∈ upper t := by
  constructor
  · rintro ⟨N,hn⟩
    refine ⟨N, fun n he => ?_⟩
    have z := hn (n+1) (by omega)
    rw [h] at z
    exact le_of_add_le_add_left z
  · rintro ⟨N,hn⟩
    refine ⟨N+1, ?_⟩
    rintro (_|n) he
    · omega
    rw [h]
    exact add_le_add_right (hn n (by omega)) c

theorem shift (s t : ℕ → ℝ) (c : ℝ) (h : ∀ n, s (n+1) = c + t n)
    (hs : (upper s).Nonempty ∧ BddBelow (upper s))
    (ht : (upper t).Nonempty ∧ BddBelow (upper t)) :
    sInf (upper s) = c + sInf (upper t) := by
  apply le_antisymm
  · apply sub_le_iff_le_add'.mp
    exact le_csInf ht.1 fun b hb => sub_le_iff_le_add'.mpr
      (csInf_le hs.2 ((translate s t c b h).mpr hb))
  · apply le_csInf hs.1
    intro a ha
    have v := csInf_le ht.2 ((translate s t c (a-c) h).mp (by simpa using ha))
    linarith

theorem phase (a b rate : ℝ) (event : ℤ) (h : a = rate-event+b) :
    (-b : ℝ) = -a + rate - event := by linarith

theorem error (x rate : ℝ) (k n d : ℕ) (hd : 0 < d) (hr : 0 ≤ rate)
    (hu : rate ≤ 1) (gap : |(k:ℝ) - n/(d:ℝ)| ≤ 1) :
    |((⌊x+k*rate⌋ - ⌊x⌋ : ℤ) : ℝ) - n/(d:ℝ)*rate| < 2 := by
  push_cast
  have h1 := Int.floor_le (x+k*rate)
  have h2 := Int.lt_floor_add_one (x+k*rate)
  have h3 := Int.floor_le x
  have h4 := Int.lt_floor_add_one x
  rcases abs_le.mp gap with ⟨l,u⟩
  rw [abs_lt]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right l hr, mul_le_mul_of_nonneg_right u hr]

theorem tags : ∀ j : Fin 8, j.val % 2 = 1 →
    (∃ o ∈ [1,3,5,7], (j.val + o) % 8 = 2) ∧
    (∃ o ∈ [1,3,5,7], (j.val + o) % 8 = 4) := by decide
end DeepThought.PhaseTower
