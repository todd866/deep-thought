import FlowContrast
namespace DeepThought.FlowExchange
open Real DeepThought.FlowContrast
noncomputable section

/-- Velocity (sin y, 0, W) independent of z. -/
def initial (b x y : ℝ) := cos x + b * sin x * sin y
def W (b t x y : ℝ) := initial b (x - t * sin y) y

set_option maxHeartbeats 1500000 in
theorem transport (b t x y : ℝ) :
    deriv (fun s => W b s x y) t + sin y * deriv (fun v => W b t v y) x = 0 := by
  have d : Differentiable ℝ (fun z => initial b z y) := by unfold initial; fun_prop
  have h := (d (x - t * sin y)).hasDerivAt
  have dt := h.comp t (((hasDerivAt_id' t).mul_const (sin y)).const_sub x)
  have dx := h.comp x ((hasDerivAt_id' x).sub_const (t * sin y))
  change HasDerivAt (fun s => W b s x y) _ t at dt
  change HasDerivAt (fun v => W b t v y) _ x at dx
  rw [dt.deriv,dx.deriv]; ring

def rate (b s c v : ℝ) := v * (s - b*c*v)

theorem initialRate (b x y : ℝ) :
    deriv (fun t => W b t x y) 0 = rate b (sin x) (cos x) (sin y) := by
  have h := transport b 0 x y
  have d := (hasDerivAt_cos x).add (((hasDerivAt_sin x).const_mul b).mul_const (sin y))
  have e : (fun v => W b 0 v y) = fun v => cos v + b * sin v * sin y := by
    funext v; simp [W,initial]
  change HasDerivAt (fun v => cos v + b * sin v * sin y) _ x at d
  rw [e,d.deriv] at h
  unfold rate; linarith

/-- Quarter turns from arbitrary phases, in sine/cosine coordinates. -/
def quad (x : ℝ) (f : ℝ → ℝ → ℝ) :=
  (f (sin x) (cos x) + f (cos x) (-sin x) + f (-sin x) (-cos x) +
    f (-cos x) (sin x)) / 4

def grid (x y : ℝ) (f : ℝ → ℝ → ℝ → ℝ) :=
  quad x fun s c => quad y fun v _ => f s c v

private theorem factor (x y : ℝ) :
    (sin x ^ 2 + cos x ^ 2)*(sin y ^ 2 + cos y ^ 2) = 1 := by
  simp [sin_sq_add_cos_sq]

theorem exchange (b x y : ℝ) :
    grid x y (fun s c v => c * rate b s c v) = -b/4 ∧
    grid x y (fun s c v => b*s*v * rate b s c v) = b/4 := by
  unfold grid quad rate
  constructor
  · linear_combination (-b/4) * factor x y
  · linear_combination (b/4) * factor x y

/-- Conditional binary sign probabilities. The three means are the
advecting speed, minus the low-mode derivative, and high-mode velocity. -/
def outcome (b r t u s _c v : ℝ) :=
  linear (r*v) 1 * linear (t*s) 1 * linear (u*(b*s*v)) 1

theorem law (b x y r t u : ℝ) :
    grid x y (outcome b r t u) = (1 + r*t*u*(b/4))/8 := by
  unfold grid quad outcome linear
  linear_combination (r*t*u*b/32) * factor x y

theorem pairs (b x y r t : ℝ) :
    grid x y (outcome b r t 1) + grid x y (outcome b r t (-1)) = 1/4 ∧
    grid x y (outcome b r 1 t) + grid x y (outcome b r (-1) t) = 1/4 ∧
    grid x y (outcome b 1 r t) + grid x y (outcome b (-1) r t) = 1/4 := by
  simp only [law]; constructor
  · ring
  constructor <;> ring

def positive (b x y : ℝ) :=
  grid x y (outcome b 1 1 1) + grid x y (outcome b 1 (-1) (-1)) +
  grid x y (outcome b (-1) 1 (-1)) + grid x y (outcome b (-1) (-1) 1)

theorem direct (b x y : ℝ) :
    2 * contrast (positive b x y) = grid x y (fun s c v => b*s*v * rate b s c v) := by
  rw [(exchange b x y).2]
  unfold positive contrast high low echo
  simp only [law]; ring

theorem conservative (b x y : ℝ) :
    grid x y (fun s c v => c * rate b s c v) +
    grid x y (fun s c v => b*s*v * rate b s c v) = 0 := by
  rw [(exchange b x y).1,(exchange b x y).2]; ring

theorem noCharge {κ : ℝ} (hk : 0 < κ) (x y : ℝ) :
    ¬ (κ * |2 * contrast (positive 1 x y)| ≤
      -(grid x y (fun s c v => c * rate 1 s c v) +
        grid x y (fun s c v => 1*s*v * rate 1 s c v))) := by
  rw [direct,conservative,(exchange 1 x y).2,abs_of_pos (by norm_num)]
  linarith
end
end DeepThought.FlowExchange
