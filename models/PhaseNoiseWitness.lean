import Mathlib.Tactic.Abel

/-! Solve the middle four tripled phases of a common A/B transcript. -/
namespace DeepThought.PhaseNoiseWitness
variable {X : Type*} [AddCommGroup X]

theorem construct (a b p q u v w x i j k l : X)
    (gap : a - b + p - 2 • q =
      -(4 • u) + 5 • v - 3 • w + 2 • x + i + j + 3 • k - 2 • l) :
    let m := b+q+(i-u)-2 • (j-v)+(k-w)-(l-x)+3 • j
    let c := m+(i-u)
    let d := m+(j-v)
    let e := m+(k-w)
    let f := m+(l-x)
    a+b-2 • c+d+p+3 • i = e ∧ b+c-2 • d+e+q+3 • j = f := by
  dsimp only
  constructor
  · apply sub_eq_zero.mp
    convert sub_eq_zero.mpr gap using 1
    abel
  · abel

theorem offset (r m u i z : X) (hz : z = m+(i-u)) (hb : r+z = i) :
    r = -m+u := by
  calc
    r = (r+z)-z := by abel
    _ = -m+u := by rw [hb,hz]; abel

end DeepThought.PhaseNoiseWitness
