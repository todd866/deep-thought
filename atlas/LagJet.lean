import LagContrast

namespace DeepThought.LagJet
open DeepThought.LagContrast
noncomputable section

def signal (x y h : ℝ) := response (1-h) [x,y,-x,-y,0]
def first (x y : ℝ) := -2*(x+y)
def second (x y : ℝ) := 5*x+3*y

theorem expansion (x y h : ℝ) :
    signal x y h = first x y*h + second x y*h^2 - (4*x+y)*h^3 + x*h^4 := by
  simp [signal, response, first, second]
  ring

theorem blind (x y : ℝ) : signal x y 0 = 0 := by simp [expansion]

theorem hiddenLine (x h : ℝ) :
    first x (-x) = 0 ∧ signal x (-x) h = x*h^2*(1-h)*(2-h) := by
  constructor <;> simp [expansion, first, second]
  ring

theorem recover (x y : ℝ) :
    (2*second x y + 3*first x y)/4 = x ∧
    (-2*second x y - 5*first x y)/4 = y := by
  unfold first second
  constructor <;> ring

end
end DeepThought.LagJet
