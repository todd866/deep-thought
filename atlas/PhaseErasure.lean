import RealRings
import Erasure

namespace DeepThought.PhaseErasure
open Complex DeepThought.Erasure DeepThought.CollectiveRead DeepThought.RealRings
open DeepThought.ClockPrecision DeepThought.EnergyTail DeepThought.RealRead
open DeepThought.SparseEar
noncomputable section
variable {n : ℕ}

theorem realise (x : Input n) :
    ∃ c : ℝ, 0 < c ∧ ∃ z w : Phases ℕ, ∀ j, coeff z j - coeff w j = c * pad x.1 j := by
  let f (j : ℕ) := pad x.1 j / (amp j:ℂ)
  let M := ∑ j ∈ Finset.range n, ‖f j‖
  have mn : 0 ≤ M := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have bd (j : ℕ) : ‖f j‖ ≤ M := by
    by_cases h : j < n
    · exact Finset.single_le_sum (f:=fun k => ‖f k‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_range.mpr h)
    · simpa [f,pad,h] using mn
  let c := (1+M)⁻¹
  have p : 0 < c := by unfold c; positivity
  have h (j : ℕ) : ‖(c:ℂ) * f j‖ ≤ 2 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p]
    unfold c
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith [bd j]
  choose z w hz hw diff using fun j => Erasure.chord _ (h j)
  refine ⟨c,p,fun j => ⟨z j,hz j⟩,fun j => ⟨w j,hw j⟩,?_⟩
  intro j
  change (amp j:ℂ)*z j - amp j*w j = _
  rw [← mul_sub,diff]
  have a := ofReal_ne_zero.mpr (pos j).ne'
  unfold f
  field_simp

theorem transfer (x : Input n) (d : ℝ) (cap : d < 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ z w : Phases ℕ, ∀ k,
      meter d z (c*x.2) k - meter d w 0 k = c * run x k := by
  obtain ⟨c,p,z,w,h⟩ := realise x
  refine ⟨c,p,z,w,?_⟩
  intro k
  have dif (t : ℝ) : hear (coeff z) t - hear (coeff w) t = c * hear (pad x.1) t := by
    rw [← subtract _ _ (finiteSignal z) (finiteSignal w)]
    simp only [hear,Pi.sub_apply,h,mul_assoc,tsum_mul_left]
  rw [projection _ cap,projection _ cap]
  unfold run reading
  have e := congrArg Complex.re (dif (2^k/2))
  rw [sub_re,re_ofReal_mul] at e
  linarith

theorem loseOne (d : ℝ) (cap : d < 1) (m : ℕ) :
    ∃ z w : Phases ℕ, z ≠ w ∧ ∃ b : ℝ, ∀ k, meter d z b k = meter d w 0 k ↔ k ≠ m := by
  obtain ⟨x,hx⟩ := impulse (n:=m+1) m (by omega)
  obtain ⟨c,p,z,w,h⟩ := transfer x d cap
  have iffAt (k : ℕ) : meter d z (c*x.2) k = meter d w 0 k ↔ k ≠ m := by
    rw [← sub_eq_zero,h,hx]
    split <;> simp_all only [mul_one,mul_zero,ne_eq,p.ne',not_true_eq_false,not_false_eq_true]
  refine ⟨z,w,?_,_,iffAt⟩
  intro e
  subst w
  have a := (iffAt (m+1)).mpr (by omega)
  have b := (iffAt m).not.mpr (by simp)
  rw [projection _ cap,projection _ cap] at a b
  simp [reading] at a b
  exact a.elim b.1 b.2

theorem loseTwo (d : ℝ) (cap : d < 1) (m l : ℕ) (ne : m ≠ l) :
    ∃ z w : Phases ℕ, z ≠ w ∧ ∀ k, k ≠ m → k ≠ l → meter d z 0 k = meter d w 0 k := by
  obtain ⟨x,b,hx,u⟩ := two (n:=m+l+1) m l ne (by omega) (by omega)
  obtain ⟨c,p,z,w,h⟩ := transfer x d cap
  simp only [b,mul_zero] at h
  refine ⟨z,w,?_,fun k a g => sub_eq_zero.mp (by rw [h,hx k a g,mul_zero])⟩
  intro e
  subst w
  have zero (k : ℕ) : run x k = 0 := by
    have eq := h k
    rw [sub_self] at eq
    exact (mul_eq_zero.mp eq.symm).resolve_left p.ne'
  exact u.elim (fun f => f (zero m)) (fun f => f (zero l))

end
end DeepThought.PhaseErasure
