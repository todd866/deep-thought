import PhaseObstruction

namespace DeepThought.PhaseTransport
open DeepThought.PhaseObstruction
open scoped ComplexConjugate
noncomputable section

def r : ℝ := Real.sqrt (1/2)
def pole : Pair := (1,0)
def south : Pair := (0,1)
def mid (u : ℂ) : Pair := (u*r,r)
def step (x y : Pair) := overlap x y = (r : ℂ)

theorem positive : 0 < r := by unfold r; positivity

theorem uniqueStep {x y z : Pair} (h : invariant y = invariant z)
    (hy : step x y) (hz : step x z) : y = z := by
  obtain ⟨u,_,rfl⟩ := (complete y z).mp h
  have he : u * (r : ℂ) = 1 * r := by
    calc
      _ = u * overlap x y := by rw [show overlap x y = _ from hy]
      _ = overlap x (rotate u y) := by simp only [overlap,rotate]; ring
      _ = 1 * r := by rw [one_mul]; exact hz
  have eu := mul_right_cancel₀ (show (r : ℂ) ≠ 0 by exact_mod_cast positive.ne') he
  simp [eu,rotate]

theorem loop (u : ℂ) (hu : ‖u‖ = 1) :
    energy pole = 1 ∧ energy (mid 1) = 1 ∧ energy south = 1 ∧
    energy (mid u) = 1 ∧ energy (rotate u pole) = 1 ∧
    step pole (mid 1) ∧ step (mid 1) south ∧ step south (mid u) ∧
    step (mid u) (rotate u pole) ∧ invariant (rotate u pole) = invariant pole := by
  have hs : r^2 = 1/2 := Real.sq_sqrt (by norm_num)
  have hc : conj u * u = 1 := by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,hu]
    norm_num
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,invariantRot pole u hu⟩
  all_goals simp [energy,pole,mid,south,step,overlap,rotate,hu,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos positive,hs]
  all_goals norm_num
  linear_combination (r : ℂ) * hc

theorem forced (u : ℂ) (hu : ‖u‖ = 1) (b c d e : Pair)
    (hb : invariant b = invariant (mid 1)) (hc : invariant c = invariant south)
    (hd : invariant d = invariant (mid u)) (he : invariant e = invariant pole)
    (ab : step pole b) (bc : step b c) (cd : step c d) (de : step d e) :
    e = rotate u pole := by
  obtain ⟨_,_,_,_,_,s,t,v,w,k⟩ := loop u hu
  obtain rfl := uniqueStep hb ab s
  obtain rfl := uniqueStep hc bc t
  obtain rfl := uniqueStep hd cd v
  exact uniqueStep (he.trans k.symm) de w

theorem retrace (u : ℂ) (hu : ‖u‖ = 1) (d e : Pair)
    (hd : invariant d = invariant (rotate u (mid 1)))
    (he : invariant e = invariant pole) (sd : step south d) (de : step d e) :
    e = pole := by
  have h := hd.trans (invariantRot (mid 1) u hu)
  obtain rfl := uniqueStep h sd (by simp [step,overlap,south,mid])
  exact uniqueStep he de (by simp [step,overlap,pole,mid])

end
end DeepThought.PhaseTransport
