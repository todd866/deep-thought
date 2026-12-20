import RealRead
namespace DeepThought.Erasure
open Complex DeepThought.SparseEar DeepThought.RealRead
noncomputable section
variable {n : ℕ}

def pad (x : Fin n → ℂ) (j : ℕ) := if h : j < n then x ⟨j,h⟩ else 0

theorem finite (x : Fin n → ℂ) : Summable (pad x) := by
  apply summable_of_ne_finset_zero (s:=Finset.range n)
  intro j hj
  simp [pad, Finset.mem_range.mpr.mt hj]

theorem formula (x : Fin n → ℂ) (t : ℝ) :
    hear (pad x) t = ∑ i : Fin n, x i * tone t i.val := by
  unfold hear
  rw [tsum_eq_sum (s:=Finset.range n),Finset.sum_range]
  · simp [pad]
  · intro j hj
    simp [pad,Finset.mem_range.mpr.mt hj]

theorem flat (x : Fin n → ℂ) (b : ℝ) (k : ℕ) (hk : 2*n ≤ k) :
    reading (pad x) b k = (∑ i, x i).re + b := by
  unfold reading
  rw [formula]
  have t (i : Fin n) : tone (2^k/2) i.val = 1 := by
    rcases Nat.even_or_odd k with ⟨m,rfl⟩ | ⟨m,rfl⟩
    · rw [← two_mul,pow_mul,show (2:ℝ)^2 = 4 by norm_num]
      exact halfSilent _ _ (by omega)
    · rw [pow_succ,pow_mul,show (2:ℝ)^2 = 4 by norm_num,mul_div_cancel_right₀ _ two_ne_zero]
      exact silent _ _ (by omega)
  simp [t]

abbrev Input (n : ℕ) := (Fin n → ℂ) × ℝ

def observe (n : ℕ) : Input n →ₗ[ℝ] (Fin (2*n+1) → ℝ) where
  toFun x k := reading (pad x.1) x.2 k.val
  map_add' := by
    intro x y
    funext k
    simp [reading,formula,add_mul,Finset.sum_add_distrib]
    ring
  map_smul' := by
    intro c x
    funext k
    simp [reading,formula,real_smul,mul_assoc,← Finset.mul_sum,mul_add]

def run (x : Input n) := reading (pad x.1) x.2

theorem clipped (x : Input n) (k : ℕ) :
    run x k = observe n x ⟨min k (2*n),by omega⟩ := by
  change reading _ _ k = reading _ _ (min k (2*n))
  by_cases h : k ≤ 2*n
  · rw [min_eq_left h]
  · rw [min_eq_right (by omega),flat _ _ _ (by omega),flat _ _ _ (by omega)]

theorem invertible (n : ℕ) : Function.Bijective (observe n) := by
  have inj : Function.Injective (observe n) := by
    intro x y e
    have h : run x = run y := by
      funext k
      rw [clipped,clipped,e]
    obtain ⟨p,q⟩ := doubling _ _ (finite x.1) (finite y.1) x.2 y.2 h
    refine Prod.ext ?_ q
    funext i
    simpa [pad] using congrFun p i.val
  refine ⟨inj,LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq ?_)⟩
  have h := (observe n).finrank_range_add_finrank_ker
  rw [LinearMap.ker_eq_bot.mpr inj] at h
  simp [Input,Module.finrank_prod,Module.finrank_pi_fintype,finrank_real_complex] at h ⊢
  omega

theorem impulse (m : ℕ) (h : m < 2*n) :
    ∃ x : Input n, ∀ k, run x k = if k = m then 1 else 0 := by
  obtain ⟨x,hx⟩ := (invertible n).2 (fun k => if k.val = m then 1 else 0)
  refine ⟨x,fun k => ?_⟩
  rw [clipped,hx]
  simp only [show min k (2*n) = m ↔ k = m by omega]

theorem scaled (x y : Input n) (c : ℝ) (k : ℕ) :
    run (x - c • y) k = run x k - c * run y k := by
  rw [clipped,clipped x,clipped y,map_sub,map_smul]
  rfl

theorem two (m l : ℕ) (ne : m ≠ l) (hm : m < 2*n) (hl : l < 2*n) :
    ∃ x : Input n, x.2 = 0 ∧ (∀ k, k ≠ m → k ≠ l → run x k = 0) ∧
      (run x m ≠ 0 ∨ run x l ≠ 0) := by
  obtain ⟨x,hx⟩ := impulse m hm
  obtain ⟨y,hy⟩ := impulse l hl
  by_cases a : y.2 = 0
  · exact ⟨y,a,fun k _ h => by simp [hy,h], Or.inr (by simp [hy])⟩
  refine ⟨x - (x.2/y.2) • y,?_,?_,Or.inl ?_⟩
  · simp [div_mul_cancel₀ _ a]
  · intro k p q
    simp [scaled,hx,hy,p,q]
  · simp [scaled,hx,hy,ne]

theorem chord (w : ℂ) (hw : ‖w‖ ≤ 2) :
    ∃ u v : ℂ, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ u - v = w := by
  by_cases e : w = 0
  · exact ⟨1,1,by simp,by simp,by simp [e]⟩
  let r := ‖w‖/2
  let s := Real.sqrt (1-r^2)
  let p := w/(‖w‖:ℂ)
  have hp : ‖p‖ = 1 := by
    simp [p,div_self (norm_ne_zero_iff.mpr e)]
  have h : s^2 = 1-r^2 := Real.sq_sqrt (by unfold r; nlinarith [norm_nonneg w])
  have unit (t : ℝ) (ht : t^2 = r^2) : ‖p * (t + (s:ℂ)*I)‖ = 1 := by
    rw [norm_mul,hp,one_mul]
    have a : ‖(t:ℂ) + s*I‖^2 = 1 := by
      rw [← normSq_eq_norm_sq,normSq_apply]
      simp
      nlinarith
    nlinarith [norm_nonneg ((t:ℂ) + s*I)]
  refine ⟨p*(r+(s:ℂ)*I),p*((-r:ℝ)+(s:ℂ)*I),unit r rfl,unit (-r) (by ring),?_⟩
  rw [← mul_sub,add_sub_add_right_eq_sub,ofReal_neg]
  unfold p r
  push_cast
  have nz := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr e)
  field_simp
  ring

end
end DeepThought.Erasure
