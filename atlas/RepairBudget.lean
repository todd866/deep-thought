import OneSpare

namespace DeepThought.RepairBudget
open DeepThought.Erasure DeepThought.OneSpare DeepThought.RealRead
open DeepThought.SparseEar Complex Filter Topology
noncomputable section

theorem zero (m : ℕ) : checkAt m 0 = 0 := by
  let k := 2*(m+1)
  have a := delta m k
  have ne : k ≠ m := by unfold k; omega
  change reading (pad (pulse m).1) (pulse m).2 k = _ at a
  rw [flat _ _ _ (by exact le_rfl)] at a
  simpa [checkAt,value,formula,ne,show tone 0 = fun _ => 1 by funext j; simp [tone]] using a

theorem combine (F : Finset ℕ) (w : ℕ → ℝ) :
    ∃ x : ℕ → ℂ, ∃ b : ℝ, Summable x ∧
      (∀ j, x j = ∑ m ∈ F, (w m:ℂ)*pad (pulse m).1 j) ∧
      ∀ t, value x b t = ∑ m ∈ F, w m * checkAt m t := by
  induction F using Finset.induction_on with
  | empty => exact ⟨0,0,summable_zero,by simp,fun t => by simp [value,hear]⟩
  | @insert m F hm ih =>
    obtain ⟨x,b,h,coef,e⟩ := ih
    let y := fun j => (w m:ℂ) * pad (pulse m).1 j
    have hy : Summable y := (finite (pulse m).1).mul_left _
    refine ⟨y+x,w m*(pulse m).2+b,hy.add h,?_,?_⟩
    · intro j
      simp [Finset.sum_insert hm,y,coef]
    intro t
    have plus : hear (y+x) t = hear y t + hear x t := by
      simp only [hear,Pi.add_apply,add_mul]
      exact (audible y hy t).tsum_add (audible x h t)
    rw [Finset.sum_insert hm,← e,← scalar]
    change value (y+x) _ t = value y _ t + value x b t
    simp only [value,plus,add_re]
    ring

theorem bounded (x : ℕ → ℂ) (b : ℝ) (hx : Summable x)
    (zeroAt : value x b 0 = 0) (reads : ∀ k, |reading x b k| ≤ 1) (j : ℕ) :
    ‖x j‖ ≤ 10 := by
  have data (k : ℕ) (_ : True) : |(changeAt x k).re| + |(bend x k).re| ≤ 4 := by
    have f := reads (2*k+1)
    have g := reads (2*k)
    unfold reading at f g
    rw [pow_succ,pow_mul,show (2:ℝ)^2 = 4 by norm_num,mul_div_cancel_right₀ _ two_ne_zero] at f
    rw [pow_mul,show (2:ℝ)^2 = 4 by norm_num] at g
    unfold value at zeroAt
    have p := abs_le.mp f
    have q := abs_le.mp g
    have h₁ : |(changeAt x k).re| ≤ 1 := by
      simp [changeAt]
      apply abs_le.mpr
      constructor <;> linarith
    have h₂ : |(bend x k).re| ≤ 3 := by
      simp [bend,mul_re]
      apply abs_le.mpr
      constructor <;> linarith
    linarith
  have a := stable x hx 4 0 (fun _ => True) data (by simp) j
  norm_num at a
  exact a

theorem slope (x : ℕ → ℂ) (b t : ℝ) (hx : Summable x)
    (zeroAt : value x b 0 = 0) (reads : ∀ k, |reading x b k| ≤ 1) :
    |value x b t| ≤ 40*Real.pi*|t|/3 := by
  have s := (audible x hx t).hasSum.sub (audible x hx 0).hasSum
  have g := (hasSum_geometric_of_lt_one (r:=(1/4:ℝ)) (by norm_num)
    (by norm_num)).mul_left (10*Real.pi*|t|)
  have bd : ‖hear x t - hear x 0‖ ≤ 10*Real.pi*|t| * (1-1/4)⁻¹ := by
    apply s.norm_le_of_bounded g
    intro j
    rw [← mul_sub,norm_mul,show tone 0 j = 1 by simp [tone]]
    apply le_trans (mul_le_mul (bounded x b hx zeroAt reads j)
      (chord (Real.pi*t/4^j)) (norm_nonneg _) (by norm_num))
    rw [abs_div,abs_mul,abs_of_pos Real.pi_pos,abs_of_pos (by positivity : (0:ℝ)<4^j),div_pow,one_pow]
    exact le_of_eq (by ring)
  have a := (abs_re_le_norm _).trans bd
  unfold value at *
  rw [sub_re,show (hear x 0).re = -b by linarith,sub_neg_eq_add] at a
  linarith

theorem budget (F : Finset ℕ) (s : ℝ) :
    ∑ m ∈ F, |checkAt m s| ≤ 40*Real.pi*|s|/3 := by
  let w (m : ℕ) : ℝ := if 0 ≤ checkAt m s then 1 else -1
  obtain ⟨x,b,hx,_,e⟩ := combine F w
  have z : value x b 0 = 0 := by simp [e,zero]
  have r (k : ℕ) : |reading x b k| ≤ 1 := by
    change |value x b (2^k/2)| ≤ 1
    rw [e]
    simp only [delta,mul_ite,mul_one,mul_zero,eq_comm (a:=k)]
    rw [Finset.sum_ite_eq']
    unfold w
    split_ifs <;> norm_num
  have a := slope x b s hx z r
  have eq (m : ℕ) : w m * checkAt m s = |checkAt m s| := by
    unfold w
    split
    · rename_i h
      simp [abs_of_nonneg h]
    · rename_i h
      simp [abs_of_neg (lt_of_not_ge h)]
  rw [e] at a
  simp_rw [eq] at a
  exact (le_abs_self _).trans a

theorem fading (s : ℝ) : Tendsto (fun m => |checkAt m s|) atTop (𝓝 0) := by
  have h : Summable (fun m => |checkAt m s|) :=
    summable_of_sum_le (fun _ => abs_nonneg _) (fun k => budget k s)
  exact h.tendsto_atTop_zero

def coeff (m j : ℕ) := pad (pulse m).1 j

theorem component (F : Finset ℕ) (j : ℕ) (L : ℂ →ₗ[ℝ] ℝ) (hl : ∀ z, |L z| ≤ ‖z‖) :
    ∑ m ∈ F, |L (coeff m j)| ≤ 10 := by
  let w (m : ℕ) : ℝ := if 0 ≤ L (coeff m j) then 1 else -1
  obtain ⟨x,b,hx,c,e⟩ := combine F w
  have z : value x b 0 = 0 := by simp [e,zero]
  have r (k : ℕ) : |reading x b k| ≤ 1 := by
    change |value x b (2^k/2)| ≤ 1
    rw [e]
    simp only [delta,mul_ite,mul_one,mul_zero,eq_comm (a:=k)]
    rw [Finset.sum_ite_eq']
    unfold w
    split_ifs <;> norm_num
  have eq (m : ℕ) : L ((w m:ℂ)*pad (pulse m).1 j) = |L (coeff m j)| := by
    change L ((w m:ℂ)*coeff m j) = _
    rw [← real_smul,map_smul,smul_eq_mul]
    unfold w
    split
    · rename_i h
      simp [abs_of_nonneg h]
    · rename_i h
      simp [abs_of_neg (lt_of_not_ge h)]
  have a := (le_abs_self _).trans ((hl _).trans (bounded x b hx z r j))
  rw [c j,map_sum] at a
  simpa only [eq] using a

theorem column (F : Finset ℕ) (j : ℕ) : ∑ m ∈ F, ‖coeff m j‖ ≤ 20 := by
  apply le_trans (Finset.sum_le_sum (s:=F) fun m _ => norm_le_abs_re_add_abs_im (coeff m j))
  rw [Finset.sum_add_distrib]
  rw [show (20:ℝ) = 10+10 by norm_num]
  exact add_le_add (component F j reLm abs_re_le_norm) (component F j imLm abs_im_le_norm)

def cap (L j : ℕ) : ℝ := if j < L then 2 else Real.pi*(1/4:ℝ)^(j-L)

theorem mass (L : ℕ) : HasSum (cap L) (2*L+4*Real.pi/3) := by
  have g := (hasSum_geometric_of_lt_one (r:=(1/4:ℝ)) (by norm_num) (by norm_num)).mul_left Real.pi
  have h : HasSum (fun j => cap L (j+L)) (4*Real.pi/3) := by
    convert g using 1
    · funext j
      simp [cap]
    · ring
  have e : ∑ j ∈ Finset.range L, cap L j = 2*L := by
    rw [Finset.sum_congr rfl (g:=fun _ => (2:ℝ)) (fun i hi => by
      simp [cap,Finset.mem_range.mp hi])]
    simp [mul_comm]
  simpa only [e] using h.sum_range_add

theorem chordBound (L j : ℕ) (s : ℝ) (hs : |s| ≤ 4^L) :
    ‖tone s j - 1‖ ≤ cap L j := by
  unfold cap
  split
  · have h := norm_sub_le (tone s j) 1
    simp only [tone,norm_exp_ofReal_mul_I,norm_one] at h
    exact le_trans h (by norm_num)
  · rename_i hj
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hj)
    apply (SparseEar.chord _).trans
    rw [abs_div,abs_mul,abs_of_pos Real.pi_pos,abs_of_pos (by positivity : (0:ℝ)<4^(L+k)),
      Nat.add_sub_cancel_left,pow_add,div_pow,one_pow]
    field_simp
    nlinarith [Real.pi_pos]

theorem perGap (L m N : ℕ) (hm : m < N) (s : ℝ) (hs : |s| ≤ 4^L) :
    |checkAt m s| ≤ ∑ j ∈ Finset.range N, ‖coeff m j‖ * cap L j := by
  have eq (t : ℝ) : hear (pad (pulse m).1) t =
      ∑ j ∈ Finset.range N, coeff m j * tone t j := by
    apply tsum_eq_sum
    intro j hj
    have h : ¬ j < m+1 := by simp at hj; omega
    simp [pad,h]
  have h0 := zero m
  unfold checkAt value at *
  rw [eq 0] at h0
  rw [eq s,show (pulse m).2 = -(∑ j ∈ Finset.range N, coeff m j * tone 0 j).re by linarith,
    ← sub_eq_add_neg,← sub_re,← Finset.sum_sub_distrib]
  apply (abs_re_le_norm _).trans
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [← mul_sub,norm_mul,show tone 0 j = 1 by simp [tone]]
  exact mul_le_mul_of_nonneg_left (chordBound L j s hs) (norm_nonneg _)

theorem window (L : ℕ) (F : Finset ℕ) (s : ℕ → ℝ) (hs : ∀ m, |s m| ≤ 4^L) :
    ∑ m ∈ F, |checkAt m (s m)| ≤ 20*(2*L+4*Real.pi/3) := by
  let N := F.sup id + 1
  have hn (m : ℕ) (hm : m ∈ F) : m < N := Nat.lt_succ_of_le (Finset.le_sup (f:=id) hm)
  have nonneg (j : ℕ) : 0 ≤ cap L j := by unfold cap; split <;> positivity
  apply (Finset.sum_le_sum (s:=F) (fun m hm => perGap L m N (hn m hm) _ (hs m))).trans
  rw [Finset.sum_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (show ∑ j ∈ Finset.range N, cap L j ≤ 2*L+4*Real.pi/3 by
      rw [← (mass L).tsum_eq]
      exact (mass L).summable.sum_le_tsum _ (fun j _ => nonneg j)) (by norm_num : (0:ℝ) ≤ 20))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (column F j) (nonneg j)

theorem uniform (L : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ m in atTop, ∀ s : ℝ, |s| ≤ 4^L → |checkAt m s| < ε := by
  classical
  have chooseTime (m : ℕ) : ∃ s : ℝ, |s| ≤ 4^L ∧
      (∀ t : ℝ, |t| ≤ 4^L → |checkAt m t| < ε) ∨
      (|s| ≤ 4^L ∧ ε ≤ |checkAt m s|) := by
    by_cases h : ∀ t : ℝ, |t| ≤ 4^L → |checkAt m t| < ε
    · exact ⟨0,Or.inl ⟨by rw [abs_zero]; positivity,h⟩⟩
    push Not at h
    obtain ⟨s,a,b⟩ := h
    exact ⟨s,Or.inr ⟨a,b⟩⟩
  choose s hs using chooseTime
  have b (m : ℕ) := (hs m).elim And.left And.left
  have a : Summable (fun m => |checkAt m (s m)|) :=
    summable_of_sum_le (fun _ => abs_nonneg _) (fun F => window L F s b)
  filter_upwards [a.tendsto_atTop_zero.eventually (gt_mem_nhds he)] with m hm
  exact (hs m).elim And.right (fun e => ((not_lt_of_ge e.2) hm).elim)

end
end DeepThought.RepairBudget
