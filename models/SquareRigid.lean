import Std

/-! Group Pauli pairings by the support on BCD, summing over the
factor on A. Each coefficient is in common integer units. -/
namespace DeepThought.SquareRigid

structure Pairings where
  empty : Int
  b : Int
  c : Int
  d : Int
  bc : Int
  bd : Int
  cd : Int
  bcd : Int

def total (p : Pairings) : Int :=
  p.empty + p.b + p.c + p.d + p.bc + p.bd + p.cd + p.bcd

def eraseB (p : Pairings) : Int := p.empty + p.c + p.d + p.cd
def eraseC (p : Pairings) : Int := p.empty + p.b + p.d + p.bd
def eraseD (p : Pairings) : Int := p.empty + p.b + p.c + p.bc

theorem cancellation (p : Pairings)
    (full : total p = 0) (eb : eraseB p = 0)
    (ec : eraseC p = 0) (ed : eraseD p = 0)
    (b : p.b = 0) (c : p.c = 0) (d : p.d = 0)
    (odd : p.bcd = 0) : p.empty = 0 := by
  unfold total at full
  unfold eraseB at eb
  unfold eraseC at ec
  unfold eraseD at ed
  omega

theorem mass (scale eig original flipped : Int)
    (dominates : eig ≤ original) (same : original = flipped)
    (disjoint : original + flipped ≤ scale) : 2*eig ≤ scale := by
  omega

theorem purity (scale : Int) (spectrum : List Int)
    (valid : ∀ x ∈ spectrum, 0 ≤ x ∧ 2*x ≤ scale) :
    2*(spectrum.map (fun x => x*x)).sum ≤ scale*spectrum.sum := by
  induction spectrum with
  | nil => simp
  | cons x xs ih =>
    have hx := valid x (by simp)
    have bound := Int.mul_le_mul_of_nonneg_right hx.2 hx.1
    have tail := ih (fun y hy => valid y (List.mem_cons_of_mem x hy))
    simp only [List.map_cons, List.sum_cons, Int.mul_add]
    rw [Int.mul_assoc] at bound
    exact Int.add_le_add bound tail

end DeepThought.SquareRigid
