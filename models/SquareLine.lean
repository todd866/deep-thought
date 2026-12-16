import SquareBudget

/-! A qubit reply with four effects. In the even sign convention the
entries are +++, +--, -+-, --+. A column can flip its last sign. -/
namespace DeepThought.SquareLine
open scoped RealInnerProductSpace
open SquareBudget
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem parseval (x y z w : E) :
    ‖x+y+z+w‖^2 + ‖x+y-z-w‖^2 + ‖x-y+z-w‖^2 + ‖x-y-z+w‖^2 =
    4*(‖x‖^2 + ‖y‖^2 + ‖z‖^2 + ‖w‖^2) := by
  simp only [norm_add_sq_real,norm_sub_sq_real,inner_add_left,inner_sub_left]
  ring

theorem energy (p q r s : ℝ) (x y z w : E)
    (total : p+q+r+s = 1) (hp : ‖x‖ ≤ p) (hq : ‖y‖ ≤ q)
    (hr : ‖z‖ ≤ r) (hs : ‖w‖ ≤ s) :
    ‖x+y-z-w‖^2 + ‖x-y+z-w‖^2 + ‖x-y-z+w‖^2 ≤
      1 + |p+q-r-s|^2 + |p-q+r-s|^2 + |p-q-r+s|^2 := by
  have scalar := parseval p q r s
  simp only [Real.norm_eq_abs,sq_abs,total,one_pow] at scalar
  simp only [sq_abs]
  have sq (u : E) (a : ℝ) (h : ‖u‖ ≤ a) : ‖u‖^2 ≤ a^2 :=
    pow_le_pow_left₀ (norm_nonneg _) h 2
  linarith [parseval x y z w,sq_nonneg ‖x+y+z+w‖,sq x p hp,sq y q hq,sq z r hr,sq w s hs]

theorem pair (p q r s : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (lp : p ≤ 1/2) (lq : q ≤ 1/2) (lr : r ≤ 1/2) (ls : s ≤ 1/2) :
    |p+q-r-s| + |p-q+r-s| ≤ 1 := by
  rw [abs_eq_max_neg,abs_eq_max_neg]
  simp only [max_def]
  split_ifs <;> linarith

/-- One bias must be large. The three maxima bound
cell correlations given by max of the bias and vector norm. -/
theorem force (a b c u v w : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hu : u ≤ 1) (hv : v ≤ 1) (hw : w ≤ 1)
    (budget : a ≤ 1/2 → b ≤ 1/2 → c ≤ 1/2 → a+b+c ≤ 81/100)
    (en : u^2+v^2+w^2 ≤ 1+a^2+b^2+c^2)
    (high : 219/100 < max a u + max b v + max c w) :
    1/2 < a ∨ 1/2 < b ∨ 1/2 < c := by
  by_contra! h
  have sum := budget h.1 h.2.1 h.2.2
  have sq : u^2+v^2+w^2 ≤ 281/200 := by
    nlinarith [mul_nonneg ha (sub_nonneg.mpr h.1),mul_nonneg hb (sub_nonneg.mpr h.2.1),
      mul_nonneg hc (sub_nonneg.mpr h.2.2)]
  have p := one_small_entry a v w h.1 (by linarith [sq_nonneg u])
  have q := one_small_entry b u w h.2.1 (by linarith [sq_nonneg v])
  have r := one_small_entry c u v h.2.2 (by linarith [sq_nonneg w])
  have t := no_small_line u v w sq
  simp only [max_def] at high
  split_ifs at high <;> linarith

end
end DeepThought.SquareLine
