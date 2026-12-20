import Mathlib

noncomputable section
namespace DeepThought.FisherLift

structure Block where
  a : ℝ
  b : ℝ
  c : ℝ

def q (p : Block) (x y : ℝ) := (p.a*x^2 + 2*p.b*x*y + p.c*y^2)/2
def pair (p : Block) (x y z : ℝ) := (z, z + q p x y)
def dot (u v : ℝ × ℝ) := u.1*v.1 + u.2*v.2
def sub (u v : ℝ × ℝ) := (u.1-v.1, u.2-v.2)
def diag (r : ℝ) := (r,r)

/-- Dropping the last observation pair recovers exactly the previous record.
    Keeping it cannot reduce squared Euclidean separation. -/
theorem separation (u v : ℝ × ℝ) (base : ℝ) :
    base ≤ base + dot (sub u v) (sub u v) := by
  simp only [dot,sub]
  nlinarith [sq_nonneg (u.1-v.1),sq_nonneg (u.2-v.2)]

/-- Centered second difference at the origin, exact for these quadratics. -/
def second (p : Block) (x y : ℝ) : ℝ × ℝ :=
  let f := pair p x y 0
  let g := pair p (-x) (-y) 0
  (f.1+g.1, f.2+g.2)

theorem hessian (p : Block) (x y t : ℝ) :
    second p (t*x) (t*y) = (0,t^2*(p.a*x^2 + 2*p.b*x*y + p.c*y^2)) := by
  simp [second,pair,q]
  ring

def mixed (p : Block) : ℝ × ℝ :=
  let u := sub (sub (second p 1 1) (second p 1 0)) (second p 0 1)
  (u.1/2,u.2/2)

def normal (u : ℝ × ℝ) := sub u (diag ((u.1+u.2)/2))

theorem orthogonal (u : ℝ × ℝ) (r : ℝ) : dot (normal u) (diag r) = 0 := by
  simp only [dot,normal,sub,diag]
  ring

theorem uniqueProjection (u : ℝ × ℝ) (r : ℝ) :
    dot (sub u (diag r)) (diag 1) = 0 ↔ r = (u.1+u.2)/2 := by
  simp only [dot,sub,diag]
  constructor <;> intro h <;> linarith

def gauss (xx xy yy : ℝ × ℝ) := dot xx yy - dot xy xy
def contribution (p : Block) := gauss (normal (second p 1 0))
  (normal (mixed p)) (normal (second p 0 1))
def fixedSlice (p : Block) := gauss (second p 1 0) (mixed p) (second p 0 1)

theorem blockLaw (p : Block) : contribution p = (p.a*p.c-p.b^2)/2 := by
  simp only [contribution,gauss,dot,normal,sub,diag,mixed,second,pair,q]
  ring

theorem sliceLaw (p : Block) : fixedSlice p = 2 * contribution p := by
  rw [blockLaw]
  simp only [fixedSlice,gauss,dot,sub,mixed,second,pair,q]
  ring

/-- The initial mean graph is (x,y,(x²+y²)/2). Its normal Hessian is I. -/
def K (p : ℕ → Block) : ℕ → ℝ
  | 0 => 1
  | n+1 => K p n + contribution (p n)

theorem change (p : ℕ → Block) (n : ℕ) :
    K p (n+1) - K p n = ((p n).a*(p n).c-(p n).b^2)/2 := by
  rw [K,blockLaw]
  ring

theorem arbitraryProfile (f : ℕ → ℝ) (start : f 0 = 1) :
    ∃ p : ℕ → Block, ∀ n, K p n = f n := by
  refine ⟨fun i => ⟨1,0,2*(f (i+1)-f i)⟩,?_⟩
  intro n
  induction n with
  | zero => exact start.symm
  | succ n ih => rw [K,ih,blockLaw]; ring

def saddle (b : ℝ) : Block := ⟨0,b,0⟩

theorem saddleLaw (b : ℝ) (n : ℕ) :
    K (fun _ => saddle b) n = 1 - (n : ℝ)*b^2/2 := by
  induction n with
  | zero => simp [K]
  | succ n ih => rw [K,ih,blockLaw,Nat.cast_succ]; unfold saddle; ring

theorem signTest (b : ℝ) (n : ℕ) :
    K (fun _ => saddle b) n < 0 ↔ 2 < (n : ℝ)*b^2 := by
  rw [saddleLaw]
  constructor <;> intro h <;> linarith

theorem independent (n : ℕ) : K (fun _ => saddle 0) n = 1 := by
  simp [saddleLaw]

/-- Squared Frobenius norm of the Hessian of the added quadratic. -/
def strength (p : Block) := p.a^2 + 2*p.b^2 + p.c^2

theorem sharpStep (p : Block) : 4 * |contribution p| ≤ strength p := by
  rw [blockLaw]
  unfold strength
  rcases le_total 0 ((p.a*p.c-p.b^2)/2) with h|h
  · rw [abs_of_nonneg h]
    nlinarith [sq_nonneg (p.a-p.c),sq_nonneg p.b]
  · rw [abs_of_nonpos h]
    nlinarith [sq_nonneg (p.a+p.c)]

theorem variation (p : ℕ → Block) (n : ℕ) :
    4 * |K p n - 1| ≤ ∑ i ∈ Finset.range n, strength (p i) := by
  induction n with
  | zero => simp [K]
  | succ n ih =>
    rw [Finset.sum_range_succ,K,add_sub_right_comm]
    linarith [abs_add_le (K p n - 1) (contribution (p n)), sharpStep (p n)]

theorem noReversal (p : ℕ → Block) (n : ℕ)
    (budget : ∑ i ∈ Finset.range n, strength (p i) ≤ 4) : 0 ≤ K p n := by
  linarith [variation p n, neg_le_abs (K p n - 1)]

theorem exactCost (t : ℝ) :
    ∃ p : Block, contribution p = t ∧ strength p = 4*|t| := by
  let r := Real.sqrt (2*|t|)
  have h : r^2 = 2*|t| := Real.sq_sqrt (by positivity)
  rcases le_total 0 t with ht|ht
  · refine ⟨⟨r,0,r⟩,?_⟩
    rw [blockLaw]
    simp only [strength,abs_of_nonneg ht] at *
    constructor <;> nlinarith
  · refine ⟨⟨0,r,0⟩,?_⟩
    rw [blockLaw]
    simp only [strength,abs_of_nonpos ht] at *
    constructor <;> nlinarith

theorem profileBudget (p : ℕ → Block) (n : ℕ) :
    4 * (∑ i ∈ Finset.range n, |K p (i+1) - K p i|) ≤
      ∑ i ∈ Finset.range n, strength (p i) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [K,add_sub_cancel_left]
  exact sharpStep _

theorem optimalProfile (f : ℕ → ℝ) (start : f 0 = 1) :
    ∃ p : ℕ → Block, (∀ n, K p n = f n) ∧ ∀ n,
      (∑ i ∈ Finset.range n, strength (p i)) =
        4 * ∑ i ∈ Finset.range n, |f (i+1) - f i| := by
  choose p hp cost using fun i : ℕ => exactCost (f (i+1) - f i)
  refine ⟨p,?_,?_⟩
  · intro n
    induction n with
    | zero => exact start.symm
    | succ n ih => rw [K,ih,hp]; ring
  · intro n
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => cost i)

end DeepThought.FisherLift
