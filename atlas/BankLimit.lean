import BankGeometry

namespace DeepThought.BankLimit
open DeepThought.BankGeometry DeepThought.BankController
noncomputable section

def scale (c : ℝ) (p : Mode) : Mode := (c*p.1, c*p.2)

theorem scaled (c : ℝ) (l : List ℝ) (z : Mode) :
    runPulses (l.map (c * ·)) (scale c z) = scale c (runPulses l z) := by
  induction l generalizing z with
  | nil => rfl
  | cons a l ih =>
    have ht : tick (c*a) (scale c z) = scale c (tick a z) := by
      simp [tick, scale, mul_sub]
    simp only [List.map_cons, runPulses, ht, ih]

theorem scale_box {r c : ℝ} (hc : 0 ≤ c) (p : Mode) (h : Box r p) :
    Box (c*r) (scale c p) := by
  simp only [Box, scale, abs_mul, abs_of_nonneg hc]
  exact ⟨mul_le_mul_of_nonneg_left h.1 hc, mul_le_mul_of_nonneg_left h.2 hc⟩

def extend (n : ℕ) (z : Fin n → Mode) (j : ℕ) : Mode :=
  if h : j < n then scale (1/2^n) (z ⟨n-1-j, by omega⟩) else (0,0)

theorem inside (n : ℕ) (z : Fin n → Mode)
    (h : ∀ i, Box (((2^(i.val+1) : ℕ) : ℝ)) (z i)) (j : ℕ) :
    Box (1/2^j) (extend n z j) := by
  unfold extend
  split
  · rename_i hj
    let i : Fin n := ⟨n-1-j, by omega⟩
    have hb := scale_box (show (0:ℝ) ≤ 1/2^n by positivity) _ (h i)
    have eq : (1:ℝ)/2^n * (((2^(i.val+1) : ℕ) : ℝ)) = 1/2^j := by
      push_cast
      rw [div_mul_eq_mul_div, one_mul, div_eq_div_iff (by positivity) (by positivity),
        ← pow_add, one_mul, show i.val+1+j = n by dsimp [i]; omega]
    rw [eq] at hb
    exact hb
  · simp only [Box, abs_zero]
    constructor <;> positivity

theorem lower (n bits : ℕ) (select : (ℕ → Mode) → (Fin bits → Bool))
    (drive : (Fin bits → Bool) → ℕ → List ℝ)
    (ok : ∀ z : ℕ → Mode, (∀ j, Box (1/2^j) (z j)) →
      ∀ j, Box (1/2^n) (runPulses (drive (select z) j) (z j))) :
    n*(n+1) ≤ bits := by
  refine dyadic_lower n bits (fun z => select (extend n z))
    (fun w i => (drive w (n-1-i.val)).map ((2:ℝ)^n * ·)) ?_
  intro z hz i
  let j := n-1-i.val
  have hb := scale_box (show (0:ℝ) ≤ 2^n by positivity) _ (ok _ (inside n z hz) j)
  have eq : (2:ℝ)^n * (1/2^n) = 1 := by rw [mul_one_div, div_self (by positivity)]
  have hi : scale (2^n) (extend n z j) = z i := by
    unfold extend
    rw [dite_eq_left (show j < n by dsimp [j]; omega)]
    have e : (⟨n-1-j, by dsimp [j]; omega⟩ : Fin n) = i := by
      apply Fin.ext
      dsimp [j]
      omega
    simp [e, scale]
  rw [eq, ← scaled, hi] at hb
  exact hb

end
end DeepThought.BankLimit
