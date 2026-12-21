import SlipCode
namespace DeepThought.SlipGap
open PhaseTravel SlipSpacing SlipDrag SlipCode Finset
noncomputable section
variable {b E : ℝ} {p : Motion}

def Near (b E : ℝ) (p : Motion) :=
  ∀ n, Budget (3*b) b p n (n * low (3*b) b + E)

private theorem lift_int (p : Motion) (i : ℕ) : ∃ k : ℤ, Travel p i = offset i+k := by
  have e : (↑(Travel p i-offset i) : HarmonicGrid.C) = 0 := by
    rw [Travel,AddCircle.coe_sub,p.finish,sub_self]
  obtain ⟨k,h⟩ := (AddCircle.coe_eq_zero_iff _).mp e
  rw [zsmul_eq_mul,mul_one] at h
  exact ⟨k,by linarith⟩

theorem quantized (hb : 0 < b) (p : Motion) (i : ℕ) :
    ∃ k : ℕ, site (3*b) b p i = low (3*b) b + 4*b*k := by
  obtain ⟨m,hm⟩ := lift_int p i
  obtain ⟨n,hn⟩ := lift_int p (i+1)
  rw [offset] at hn
  have sign : ∃ s : ℤ, offset i = (s:ℝ)/3 ∧ s^2 = 1 := by
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1/3)).mp (size i) with e|e
    · exact ⟨1,by simpa using e,by norm_num⟩
    · exact ⟨-1,by rw [e]; norm_num,by norm_num⟩
  obtain ⟨s,hs,sq⟩ := sign
  let z := m^2 - m*n + n^2 + s*(m-n)
  have eq : site (3*b) b p i = low (3*b) b + 4*b*z := by
    have j : (s:ℝ)^2 = 1 := by exact_mod_cast sq
    unfold site low winding z
    rw [hm,hn,hs]
    push_cast
    linear_combination 4*b/3*j
  have non : 0 ≤ (z:ℝ) := by
    by_contra! neg
    linarith [independent le_rfl hb.le p i,mul_neg_of_pos_of_neg hb neg]
  have zn : 0 ≤ z := by exact_mod_cast non
  have cast : (z.toNat:ℝ) = z := by exact_mod_cast Int.toNat_of_nonneg zn
  exact ⟨z.toNat,by rw [cast,eq]⟩

private theorem single (f : ℕ → ℝ) (c : ℝ) (l : ∀ i, c ≤ f i)
    (h : ∀ n : ℕ, (∑ i ∈ range n, f i) ≤ n*c+E) (i : ℕ) : f i ≤ c+E := by
  have u := h (i+1)
  rw [sum_range_succ,Nat.cast_succ] at u
  have v : (i:ℝ)*c ≤ ∑ j ∈ range i, f j := by
    simpa using (sum_le_sum (s:=range i) (fun j _ => l j))
  linarith

theorem locked (hb : 0 < b) (h : Near b E p) (small : E < 4*b) (i : ℕ) :
    site (3*b) b p i = low (3*b) b := by
  obtain ⟨k,e⟩ := quantized hb p i
  have l := single _ _ (independent le_rfl hb.le p) (fun n => endpoints p n (h n)) i
  by_cases z : k = 0
  · simpa [z] using e
  have a : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  nlinarith

theorem routes (hb : 0 < b) (h : Near b E p) (small : E < 4*b) :
    ∃ w, Allowed w ∧ ∀ i, Travel p i = turn w i := by
  classical
  let w (i : ℕ) : Bool := decide (Travel p i ≠ offset i)
  have val (i) : Travel p i = turn w i := by
    unfold turn w
    by_cases e : Travel p i = offset i
    · simp [e]
    · simp only [decide_eq_true e,↓reduceIte]
      exact (cost_choices hb i (locked hb h small i)).resolve_left e
  refine ⟨w,?_,val⟩
  intro i a
  have eq (j) : Travel p j = Travel (drive w) j := by
    rw [val]
    change _ = (1:ℝ)*turn w j
    rw [one_mul]
  have f := locked hb h small i
  have g : site (3*b) b p i = site (3*b) b (drive w) i := by
    unfold site winding
    rw [eq i,eq (i+1)]
  rw [g,encoded,a,Bool.true_and] at f
  cases e : w (i+1)
  · rfl
  · rw [e,ite_eq_left rfl,ite_eq_left rfl] at f
    linarith

theorem sharp (hb : 0 < b) : ∃ w, ¬ Allowed w ∧ Near b (4*b) (drive w) := by
  let w (i : ℕ) := decide (i ≤ 1)
  refine ⟨w,fun h => by have e := h 0 (by decide); contradiction,?_⟩
  have cost (i) : site (3*b) b (drive w) i =
      low (3*b) b + if i = 0 then 4*b else 0 := by
    rw [encoded,show 3*b/3-b=0 by ring]
    by_cases z : i = 0
    · simp [w,z]
    · simp [w,z,show ¬ i+1 ≤ 1 by omega]
  intro n m t mono start finish
  apply (linear_budget (a:=3*b) (b:=b) w n m t mono start finish).trans
  simp only [cost,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  rw [sum_ite_eq' _ 0]
  split <;> linarith

def lag (p : Motion) (i : ℕ) := p.f i mid - (1:ℝ)/2*Travel p i
def skew (p : Motion) (i : ℕ) := delta p i mid - (1:ℝ)/2*winding p i

theorem timing (hb : 0 < b) (h : Near b E p) (i : ℕ) :
    32/5*b*(skew p i)^2 ≤ E := by
  let f (j) := step (3*b) b p j 0 mid + step (3*b) b p j mid 1
  let times : ℕ → unitInterval := fun k => if k = 0 then 0 else if k = 1 then mid else 1
  have mono : Monotone times := by
    intro j k le
    by_cases a : j = 0
    · simp [times,a]
    by_cases c : k = 1
    · rw [show j = k by omega]
    have z : times k = 1 := by simp [times,c,show k ≠ 0 by omega]
    rw [z]; exact (times j).property.2
  have u : (∑ j ∈ range (i+2), f j) ≤ ↑(i+2:ℕ) * low (3*b) b + E := by
    simpa [sum_range_succ,f,times] using h (i+2) 2 times mono rfl rfl
  have form (j) : f j = site (3*b) b p j + 4*b*(3*lag p j^2+skew p j^2) := by
    have q := split_cost (b:=b) p j mid (by norm_num [mid]) (by norm_num [mid])
    change (f j - site (3*b) b p j) * ((1:ℝ)/2*(1-1/2)) =
      b * (3*lag p j^2 + skew p j^2) at q
    linarith
  have lower (j) : low (3*b) b ≤ f j := by
    rw [form]
    exact (independent le_rfl hb.le p j).trans (le_add_of_nonneg_right (by positivity))
  have v : (i:ℝ)*low (3*b) b ≤ ∑ j ∈ range i, f j := by
    simpa using (sum_le_sum (s:=range i) (fun j _ => lower j))
  rw [sum_range_succ,sum_range_succ,form i,form (i+1)] at u
  push_cast at u
  have aux : skew p i = lag p i - 2*lag p (i+1) := by
    unfold skew lag delta winding
    ring
  have sq : 0 ≤ 5*(lag p i^2 + lag p (i+1)^2) - skew p i^2 := by
    rw [aux]
    nlinarith [sq_nonneg (2*lag p i+lag p (i+1))]
  linarith [independent le_rfl hb.le p i,independent le_rfl hb.le p (i+1),
    mul_nonneg hb.le sq,mul_nonneg hb.le (sq_nonneg (skew p (i+1)))]

theorem robust (hb : 0 < b) (h : Near b E p) {η : ℝ} (pos : 0 ≤ η)
    (hi : η < 1/4) (small : E < 32/5*b*(1/4-η)^2) :
    ∃ w, Allowed w ∧ (∀ i, Travel p i = turn w i) ∧
      ∀ i (z : HarmonicGrid.C), ‖z-record p i mid‖ ≤ η → (‖z‖ < 1/4 ↔ w i = true) := by
  have e : E < 4*b := by
    have sq : (1/4-η)^2 ≤ 1/16 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left sq hb.le]
  obtain ⟨w,ok,val⟩ := routes hb h e
  refine ⟨w,ok,val,?_⟩
  intro i z hz
  have l : |skew p i| < 1/4-η := by
    have g := (timing hb h i).trans_lt small
    have k := (mul_lt_mul_iff_right₀ (by positivity : (0:ℝ) < 32/5*b)).mp g
    nlinarith [sq_abs (skew p i)]
  have diff : record p i mid - record (drive w) i mid = (↑(skew p i) : HarmonicGrid.C) := by
    unfold record skew delta winding
    rw [← AddCircle.coe_sub,val,val]
    change (↑(p.f i mid - 2*p.f (i+1) mid - (1/2 * turn w i - 2*(1/2 * turn w (i+1))) : ℝ) :
      HarmonicGrid.C) = _
    congr 1
    ring
  have close : ‖z-record (drive w) i mid‖ < 1/4 := by
    have a := norm_add_le (z-record p i mid) (record p i mid-record (drive w) i mid)
    rw [sub_add_sub_cancel,diff,(AddCircle.norm_coe_eq_abs_iff 1 (by norm_num)).mpr
      (by rw [abs_one]; linarith)] at a
    linarith
  have v := abs_norm_sub_norm_le z (record (drive w) i mid)
  rw [signal w ok] at v
  have bounds := abs_lt.mp (v.trans_lt close)
  cases he : w i <;> norm_num [he] at bounds ⊢ <;> linarith

theorem defects (hb : 0 < b) (n : ℕ)
    (h : Budget (3*b) b p n (n * low (3*b) b + E)) :
    4*b*↑((range n).filter (fun i => low (3*b) b < site (3*b) b p i)).card ≤ E := by
  let S := (range n).filter (fun i => low (3*b) b < site (3*b) b p i)
  have g (i : ℕ) (hi : i ∈ S) : 4*b ≤ site (3*b) b p i - low (3*b) b := by
    obtain ⟨k,e⟩ := quantized hb p i
    have t := (mem_filter.mp hi).2
    have a : 1 ≤ k := by
      by_contra! bad
      rw [show k = 0 by omega] at e
      norm_num at e
      exact t.ne e.symm
    have l : (1:ℝ) ≤ k := by exact_mod_cast a
    nlinarith
  have k := sum_le_sum g
  have u := sum_le_sum_of_subset_of_nonneg (show S ⊆ range n from filter_subset _ _)
    (f:=fun i => site (3*b) b p i - low (3*b) b)
    (fun i _ _ => sub_nonneg.mpr (independent le_rfl hb.le p i))
  have c := k.trans u
  rw [sum_const,nsmul_eq_mul,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at c
  change 4*b*(S.card:ℝ) ≤ E
  linarith [endpoints p n h]

end
end DeepThought.SlipGap
