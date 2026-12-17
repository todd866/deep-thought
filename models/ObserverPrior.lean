import ObserverNoiseChoice

namespace DeepThought.ObserverPrior

-- F and A are expected scores in units of 1/144.
theorem ceiling (a b c F A : ℝ) (total : a+b+c = 1)
    (h0 : 44*b+144*c ≤ F) (h1 : 16*a+40*b+144*c ≤ F)
    (h2 : 48*a+20*b+144*c ≤ F) (h3 : 63*a+144*b ≤ F)
    (casesA : A ≤ F ∨ A ≤ 12*a+44*b+144*c ∨ A ≤ 44*a+24*b+144*c) :
    (A-F)/144 ≤ 12/1183 ∧
    ((A-F)/144 = 12/1183 → a = 144/1183 ∧ b = 576/1183 ∧ c = 463/1183) := by
  rcases casesA with h | h | h
  · constructor
    · linarith
    · intro eq; exfalso; linarith
  · constructor
    · linarith
    · intro eq
      constructor
      · apply le_antisymm <;> linarith
      constructor <;> apply le_antisymm <;> linarith
  · have small : (A-F)/144 ≤ 12/2939 := by linarith
    constructor
    · linarith
    · intro eq; exfalso; linarith

end DeepThought.ObserverPrior
