import FisherLift

noncomputable section
namespace DeepThought.GlobalFisher
open FisherLift

/-- Gram data of the three constant Hessian vectors X=Fxx, H=Fxy, Y=Fyy. -/
structure Gram where
  xx : ℝ
  xh : ℝ
  xy : ℝ
  hh : ℝ
  hy : ℝ
  yy : ℝ

def initial : Gram := ⟨1,0,1,0,0,1⟩
def extend (g : Gram) (p : Block) : Gram :=
  ⟨g.xx+p.a^2/2, g.xh+p.a*p.b/2, g.xy+p.a*p.c/2,
   g.hh+p.b^2/2, g.hy+p.b*p.c/2, g.yy+p.c^2/2⟩

theorem originStep (g : Gram) (p : Block) :
    (extend g p).xy - (extend g p).hh = g.xy - g.hh + contribution p := by
  rw [blockLaw]
  simp only [extend]
  ring

/-- Tangent columns above the identity are xX+yH and xH+yY. -/
def E (g : Gram) (x y : ℝ) := 1 + x^2*g.xx + 2*x*y*g.xh + y^2*g.hh
def F (g : Gram) (x y : ℝ) := x^2*g.xh + x*y*(g.xy+g.hh) + y^2*g.hy
def G (g : Gram) (x y : ℝ) := 1 + x^2*g.hh + 2*x*y*g.hy + y^2*g.yy
def det (g : Gram) (x y : ℝ) := E g x y * G g x y - F g x y ^ 2

/-- Adjugate contraction with the two vectors of tangent dot products. -/
def adj (e f h a b c d : ℝ) := (h*a-f*b)*c + (e*b-f*a)*d

theorem tangentSolve (e f h a b : ℝ) (ok : e*h-f^2 ≠ 0) :
    let u := (h*a-f*b)/(e*h-f^2)
    let v := (e*b-f*a)/(e*h-f^2)
    e*u+f*v = a ∧ f*u+h*v = b := by
  dsimp
  constructor <;> rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff ok] <;> ring

/-- Multiply the normal Gauss numerator by det before subtracting projections. -/
def numerator (g : Gram) (x y : ℝ) :=
  let proj := adj (E g x y) (F g x y) (G g x y)
  let hx := x*g.xh+y*g.hh
  let hy := x*g.hh+y*g.hy
  det g x y * (g.xy-g.hh) -
    proj (x*g.xx+y*g.xh) (x*g.xh+y*g.xy) (x*g.xy+y*g.hy) (x*g.hy+y*g.yy) +
    proj hx hy hx hy

def curvature (g : Gram) (x y : ℝ) := numerator g x y / (det g x y)^2

theorem atOrigin (g : Gram) : curvature g 0 0 = g.xy-g.hh := by
  simp [curvature,numerator,det,E,F,G,adj]

/-- Two saddles with matching axes vs one turned through 45 degrees. -/
def turn (b : ℝ) : Block := ⟨b,0,-b⟩
def aligned (b : ℝ) := extend (extend initial (saddle b)) (saddle b)
def crossed (b : ℝ) := extend (extend initial (saddle b)) (turn b)

theorem matched (b : ℝ) :
    strength (turn b) = strength (saddle b) ∧
    contribution (turn b) = contribution (saddle b) ∧
    strength (turn b) = 4*|contribution (turn b)| := by
  rw [blockLaw,blockLaw]
  simp only [strength,turn,saddle]
  rw [abs_of_nonpos (by nlinarith [sq_nonneg b] : (b * -b - (0:ℝ)^2)/2 ≤ 0)]
  refine ⟨?_,?_,?_⟩ <;> ring

theorem sameStart (b : ℝ) :
    curvature (aligned b) 0 0 = 1-b^2 ∧ curvature (crossed b) 0 0 = 1-b^2 := by
  rw [atOrigin,atOrigin]
  simp only [aligned,crossed,extend,initial,saddle,turn]
  constructor <;> ring

theorem alignedDet (b x y : ℝ) : det (aligned b) x y =
    1 + (1+b^2)*(x^2+y^2) + b^2*(x^2-y^2)^2 := by
  simp only [det,E,F,G,aligned,extend,initial,saddle]
  ring

theorem crossedDet (b x y : ℝ) : det (crossed b) x y =
    (1+b^2/2*(x^2+y^2))*(1+(1+b^2/2)*(x^2+y^2)) := by
  simp only [det,E,F,G,crossed,extend,initial,saddle,turn]
  ring

theorem alignedLaw (b x y : ℝ) : numerator (aligned b) x y = 1-b^2 := by
  simp only [numerator,adj,det,E,F,G,aligned,extend,initial,saddle]
  ring

theorem crossedLaw (b x y : ℝ) : numerator (crossed b) x y =
    1-b^2 - b^4/2*(x^2+y^2) := by
  simp only [numerator,adj,det,E,F,G,crossed,extend,initial,saddle,turn]
  ring

theorem alignedPositive (b x y : ℝ) (small : b^2 < 1) :
    0 < curvature (aligned b) x y := by
  rw [curvature,alignedLaw,alignedDet]
  exact div_pos (by linarith) (by positivity)

theorem crossedSign (b x y : ℝ) :
    curvature (crossed b) x y < 0 ↔ 2*(1-b^2) < b^4*(x^2+y^2) := by
  rw [curvature,crossedLaw,crossedDet,div_lt_iff₀ (by positivity),zero_mul]
  constructor <;> intro h <;> linarith

theorem boundary (x y : ℝ) :
    curvature (crossed (1/2)) x y = 0 ↔ x^2+y^2 = 24 := by
  have h : 0 < det (crossed (1/2)) x y := by rw [crossedDet]; positivity
  rw [curvature,crossedLaw,div_eq_zero_iff]
  simp only [pow_ne_zero 2 h.ne',or_false]
  constructor <;> intro k <;> linarith

/-- Sums of squared diagonal and mixed coefficients and their cross product,
    each scaled by one half. All added blocks have trace zero. -/
def family (p q r : ℝ) : Gram := ⟨1+p,r,1-p,q,-r,1+p⟩

theorem grow (p q r a b : ℝ) :
    extend (family p q r) ⟨a,b,-a⟩ =
    family (p+a^2/2) (q+b^2/2) (r+a*b/2) := by
  simp only [extend,family]
  congr 1 <;> ring

theorem radialLaw (p q r x y : ℝ) : numerator (family p q r) x y =
    1-p-q - 2*(p*q-r^2)*(x^2+y^2) := by
  simp only [numerator,adj,det,E,F,G,family]
  ring

theorem determinantLaw (p q r x y : ℝ) : det (family p q r) x y =
    1+(1+p+q)*(x^2+y^2)+(p*q-r^2)*(x^2+y^2)^2 +
    (p*(2*x*y)^2 - 2*r*(2*x*y)*(x^2-y^2) + q*(x^2-y^2)^2) := by
  simp only [det,E,F,G,family]
  ring

def valid (p q r : ℝ) := 0 ≤ p ∧ 0 ≤ q ∧ r^2 ≤ p*q

theorem quadratic {p q r : ℝ} (h : valid p q r) (u v : ℝ) :
    0 ≤ p*u^2 - 2*r*u*v + q*v^2 := by
  obtain ⟨hp,hq,hr⟩ := h
  rcases hp.eq_or_lt with e|e
  · subst p
    have : r = 0 := by nlinarith
    rw [this]
    simp only [zero_mul,mul_zero,sub_zero,zero_add]
    positivity
  apply nonneg_of_mul_nonneg_left _ e
  nlinarith only [sq_nonneg (p*u-r*v),mul_nonneg (sub_nonneg.mpr hr) (sq_nonneg v)]

theorem validStep {p q r : ℝ} (h : valid p q r) (a b : ℝ) :
    valid (p+a^2/2) (q+b^2/2) (r+a*b/2) := by
  have k := quadratic h b a
  obtain ⟨hp,hq,hr⟩ := h
  refine ⟨by positivity,by positivity,?_⟩
  nlinarith

theorem positiveDet {p q r : ℝ} (h : valid p q r) (x y : ℝ) :
    0 < det (family p q r) x y := by
  rw [determinantLaw]
  have a := quadratic h (2*x*y) (x^2-y^2)
  obtain ⟨hp,hq,hr⟩ := h
  have k := sub_nonneg.mpr hr
  positivity

theorem globalSign {p q r : ℝ} (h : valid p q r) (x y : ℝ) :
    curvature (family p q r) x y < 0 ↔
    1-p-q < 2*(p*q-r^2)*(x^2+y^2) := by
  rw [curvature,radialLaw,div_lt_iff₀ (pow_pos (positiveDet h x y) 2),zero_mul]
  exact sub_neg

theorem reversal {p q r : ℝ} (h : valid p q r) (small : p+q < 1) :
    (∃ x y, curvature (family p q r) x y < 0) ↔ r^2 < p*q := by
  constructor
  · rintro ⟨x,y,k⟩
    rw [globalSign h] at k
    by_contra! bad
    have a := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr bad)
      (show 0 ≤ x^2+y^2 by positivity)
    linarith
  · intro k
    let t := (1-p-q)/(2*(p*q-r^2)) + 1
    have u : 0 < 2*(p*q-r^2) := by linarith
    have v : 0 < 1-p-q := by linarith
    have ht : 0 ≤ t := by unfold t; positivity
    refine ⟨Real.sqrt t,0,?_⟩
    rw [globalSign h,Real.sq_sqrt ht,zero_pow (by decide : 2 ≠ 0),add_zero]
    unfold t
    rw [mul_add,mul_div_cancel₀ _ u.ne']
    linarith

theorem protectedDisk {p q r : ℝ} (h : valid p q r) (x y : ℝ)
    (inside : (p+q)^2 * (x^2+y^2) ≤ 2*(1-p-q)) :
    0 ≤ curvature (family p q r) x y := by
  rw [← not_lt,globalSign h]
  have upper : 4*(p*q-r^2) ≤ (p+q)^2 := by
    nlinarith [sq_nonneg (p-q),sq_nonneg r]
  linarith [mul_le_mul_of_nonneg_right upper (show 0 ≤ x^2+y^2 by positivity)]

end DeepThought.GlobalFisher
