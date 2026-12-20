import Mathlib

namespace DeepThought.MovingBlindSpot
noncomputable section
open Complex
variable {n : ℕ}

def phase (n : ℕ) (t : ℝ) : ℂ := exp (t * (2 * (Real.pi : ℂ) * I / n))
def view (x : Fin n → ℂ) (z : ℂ) := ∑ k, x k * z ^ k.val
def flow (t : ℝ) (x : Fin n → ℂ) (k : Fin n) := x k * phase n t ^ k.val
def site (x : Fin n → ℂ) (t : ℝ) (j : Fin n) := view x (phase n (t + j.val))

theorem add (s t : ℝ) : phase n (s+t) = phase n s * phase n t := by
  simp [phase, add_mul, exp_add]

theorem group (s t : ℝ) (x : Fin n → ℂ) : flow s (flow t x) = flow (s+t) x := by
  funext k
  simp only [flow, add, mul_pow]
  ring

theorem reverse (t : ℝ) (x : Fin n → ℂ) : flow (-t) (flow t x) = x := by
  rw [group, neg_add_cancel]
  funext k
  simp [flow, phase]

theorem read (x : Fin n → ℂ) (t : ℝ) (j : Fin n) :
    site x t j = view (flow t x) (phase n j.val) := by
  simp [site,view,flow,add,mul_pow,mul_assoc]

theorem smooth (x : Fin n → ℂ) (j : Fin n) : ContDiff ℝ ⊤ (fun t => site x t j) := by
  unfold site view phase
  have h : ContDiff ℝ ⊤ (fun t : ℝ => (t:ℂ)) := Complex.ofRealCLM.contDiff
  fun_prop

theorem clock [NeZero n] (t : ℝ) : phase n t ^ n = 1 ↔ ∃ m : ℤ, t = m := by
  have hn : (n:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hp : 2 * (Real.pi:ℂ) * I ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  unfold phase
  rw [← exp_nat_mul, exp_eq_one_iff, show (n:ℂ)*(t*(2*(Real.pi:ℂ)*I/n)) =
    t*(2*(Real.pi:ℂ)*I) by field_simp]
  simp [mul_left_inj' hp, ← Complex.ofReal_intCast]

theorem geometric (z : ℂ) :
    (∑ i : Fin n, z ^ i.val) * (z - 1) = z^n - 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => z^i)]
  exact geom_sum_mul z n

theorem vanish {z : ℂ} (h : z^n = 1) (ne : z ≠ 1) :
    (∑ i : Fin n, z^i.val) = 0 :=
  (mul_eq_zero.mp ((geometric (n:=n) z).trans (by rw [h, sub_self]))).resolve_right
    (sub_ne_zero.mpr ne)

theorem root (j : Fin n) : phase n j.val = phase n 1 ^ j.val := by
  simp [phase, exp_nat_mul]

theorem orthogonal [NeZero n] (k i : Fin n) :
    (∑ j : Fin n, (phase n j.val)^k.val / (phase n j.val)^i.val) =
      if k = i then (n:ℂ) else 0 := by
  have prim : IsPrimitiveRoot (phase n 1) n := by
    simpa [phase] using Complex.isPrimitiveRoot_exp n (NeZero.ne n)
  by_cases e : k = i
  · subst k
    simp [phase,exp_ne_zero]
  simp only [e, ↓reduceIte]
  have diff : phase n 1 ^ k.val / phase n 1 ^ i.val ≠ 1 := by
    intro h
    exact e (Fin.ext (prim.pow_inj k.isLt i.isLt
      ((div_eq_one_iff_eq (pow_ne_zero _ (by simp [phase]))).mp h)))
  have h := vanish (n:=n) (z:=phase n 1 ^ k.val / phase n 1 ^ i.val)
    (by rw [div_pow, pow_right_comm, pow_right_comm (phase n 1) i.val, prim.pow_eq_one]; simp) diff
  convert h using 1
  apply Finset.sum_congr rfl
  intro j _
  rw [root j, div_pow, pow_right_comm, pow_right_comm (phase n 1) j.val i.val]

variable [NeZero n]

theorem inverse (x : Fin n → ℂ) (i : Fin n) :
    (∑ j : Fin n, site x 0 j / (phase n j.val)^i.val) = x i * n := by
  simp only [site,zero_add,view,Finset.sum_div,mul_div_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, orthogonal]
  simp

theorem omitted (t : ℤ) : ∃! j : Fin n, phase n ((t:ℝ)+j.val) = 1 := by
  have hn : (0:ℤ) < n := by exact_mod_cast NeZero.pos n
  let j : Fin n := ⟨((-t) % n).toNat, by
    have h := Int.emod_lt_of_pos (-t) hn
    omega⟩
  have hj : (j.val:ℤ) = (-t) % n := Int.toNat_of_nonneg (Int.emod_nonneg _ hn.ne')
  have h : t + (j.val:ℤ) = -((-t)/n) * n := by
    rw [hj, neg_mul, mul_comm ((-t)/n)]
    linarith [Int.emod_add_mul_ediv (-t) n]
  have e : phase n ((t:ℝ)+j.val) = 1 := by
    unfold phase
    apply exp_eq_one_iff.mpr
    refine ⟨-((-t)/n), ?_⟩
    have a := congrArg (fun z : ℤ => (z:ℂ)) h
    simp only [Int.cast_add, Int.cast_natCast, Int.cast_mul] at a
    rw [Complex.ofReal_add, Complex.ofReal_intCast, Complex.ofReal_natCast, a]
    have nz : (n:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
    field_simp
  refine ⟨j,e,?_⟩
  intro i hi
  rw [add,root] at hi e
  have prim : IsPrimitiveRoot (phase n 1) n := by
    simpa [phase] using Complex.isPrimitiveRoot_exp n (NeZero.ne n)
  exact Fin.ext (prim.pow_inj i.isLt j.isLt
    (mul_left_cancel₀ (by simp [phase] : phase n t ≠ 0) (hi.trans e.symm)))

def Same (x y : Fin n → ℂ) := ∀ t : ℤ, ∀ j : Fin n,
  phase n ((t:ℝ) + j.val) ≠ 1 → site x t j = site y t j

omit [NeZero n] in
theorem difference (x y : Fin n → ℂ) (c : ℂ) (h : ∀ k, x k - y k = c)
    (t : ℝ) (j : Fin n) :
    site x t j - site y t j = c * ∑ k : Fin n, phase n (t+j.val)^k.val := by
  simp only [site,view,← Finset.sum_sub_distrib,← sub_mul,h,Finset.mul_sum]

theorem initial (x y : Fin n → ℂ)
    (h : ∀ j : Fin n, phase n ((↑(0:ℤ):ℝ) + j.val) ≠ 1 → site x (0:ℤ) j = site y (0:ℤ) j) :
    ∃ c : ℂ, ∀ k, x k - y k = c := by
  refine ⟨(site x 0 0 - site y 0 0) / n, ?_⟩
  intro k
  have hn : (n:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  rw [eq_div_iff hn,sub_mul,← inverse,← inverse,← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single (0 : Fin n)]
  · simp [phase]
  · intro j _ ne
    have hp : phase n ((0:ℤ) + (j.val:ℝ)) ≠ 1 := by
      simp only [Int.cast_zero,zero_add,root]
      have prim : IsPrimitiveRoot (phase n 1) n := by
        simpa [phase] using Complex.isPrimitiveRoot_exp n (NeZero.ne n)
      intro e
      exact ne (Fin.ext (prim.pow_inj j.isLt (0 : Fin n).isLt (by simpa using e)))
    have eq := h j hp
    rw [Int.cast_zero] at eq
    rw [eq,sub_self]
  · simp

theorem hidden (x y : Fin n → ℂ) :
    Same x y ↔ ∃ c : ℂ, ∀ k, x k - y k = c := by
  constructor
  · exact fun h => initial x y (h 0)
  · rintro ⟨c,h⟩ t j ne
    have hz := (clock (n:=n) (t+j.val)).mpr ⟨t+j.val, by push_cast; rfl⟩
    exact sub_eq_zero.mp ((difference x y c h t j).trans (by rw [vanish hz ne, mul_zero]))

theorem recover (x y : Fin n → ℂ) (h : Same x y) (t : ℝ)
    (off : ¬ ∃ m : ℤ, t = m) (j : Fin n) (e : site x t j = site y t j) : x = y := by
  obtain ⟨c,hc⟩ := (hidden x y).mp h
  have d := difference x y c hc t j
  rw [e,sub_self] at d
  rcases mul_eq_zero.mp d.symm with z|z
  · exact funext fun k => sub_eq_zero.mp ((hc k).trans z)
  · have g := geometric (n:=n) (phase n (t+j.val))
    rw [z,zero_mul] at g
    obtain ⟨m,hm⟩ := (clock _).mp (sub_eq_zero.mp g.symm)
    exact (off ⟨m-j.val, by push_cast; linarith⟩).elim

/-- At the opposite site of an odd ring, half a tick reveals exactly
one copy of the offset, compared with n copies at the omitted site. -/
theorem opposite (j : Fin n) (hj : 2*j.val+1 = n) :
    (∑ k : Fin n, phase n (1/2+j.val)^k.val) = 1 := by
  have hm : 2*(j.val:ℂ)+1 = n := by exact_mod_cast hj
  have hn : (n:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have e : phase n (1/2+j.val) = -1 := by
    unfold phase
    rw [← exp_pi_mul_I]
    congr 1
    push_cast
    field_simp
    rw [← hm]
    ring
  rw [e]
  have h := geometric (n:=n) (-1)
  have ho : Odd n := ⟨j.val, by omega⟩
  rw [ho.neg_one_pow] at h
  linear_combination -h/2

end
end DeepThought.MovingBlindSpot
