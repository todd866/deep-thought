import StaggeredAction

namespace DeepThought.TimingCode
open Complex DeepThought.PhaseSlips DeepThought.SlipSpeed DeepThought.EnergyTail
open DeepThought.HiddenTravel DeepThought.PhaseAction
open Filter Topology
open DeepThought.StaggeredAction (tent interval half)
noncomputable section

def offset (K : ℕ) (u : ℕ → Bool) (j : ℕ) : ℝ :=
  if K ≤ j ∧ (j-K)%2 = 1 then (if u ((j-K)/2) then 3/8 else -3/8) else 0

variable (N K : ℕ) (u : ℕ → Bool)

def wave : Angles := fun j =>
  ⟨fun t => ((t:ℝ) + offset K u j * tent t)*turn N j, by unfold tent; fun_prop⟩

def trip : Trip where
  toFun t j := ⟨(Circle.exp (wave N K u j t) : ℂ),Circle.norm_coe _⟩
  continuous_toFun := by
    apply continuous_pi
    intro j
    apply Continuous.subtype_mk
    exact (Circle.exp.continuous.comp (wave N K u j).continuous).subtype_val
  source' := by
    funext j
    apply Subtype.ext
    change (Circle.exp (((0:ℝ) + offset K u j * tent 0)*turn N j) : ℂ) = 1
    simp [tent]
  target' := by
    funext j
    apply Subtype.ext
    change (Circle.exp (((1:ℝ) + offset K u j * tent 1)*turn N j) : ℂ) = _
    rw [show tent 1 = 0 by simp [tent],mul_zero,add_zero,one_mul,arrives]; rfl

theorem valid : chart (trip N K u) (wave N K u) := by
  constructor
  · intro j
    change ((0:ℝ) + offset K u j * tent 0)*turn N j = 0
    simp [tent]
  · intro j t
    rw [show point j originBank.val = 1 by apply Circle.ext; rfl,div_one]
    rfl

theorem ratio (j : ℕ) (t : unitInterval) :
    mismatch (trip N K u t) j = Circle.exp
      (((t:ℝ)+offset K u j*tent t)*turn N j - 4*((t:ℝ)+offset K u (j+1)*tent t)*turn N (j+1)) := by
  change Circle.exp (wave N K u j t) / (Circle.exp (wave N K u (j+1) t))^4 = _
  rw [← Circle.exp_nsmul,← Circle.exp_sub,nsmul_eq_mul]
  push_cast
  rw [mul_assoc (4:ℝ)]
  rfl

theorem early (h : N ≤ K) (j : ℕ) (hj : j < N) (t : unitInterval) :
    mismatch (trip N K u t) j = 1 := by
  rw [ratio,turnStep _ _ hj]
  rw [show offset K u j = 0 by simp [offset,show ¬K ≤ j by omega],
    show offset K u (j+1) = 0 by
      unfold offset; split <;> first | omega | rfl]
  ring_nf
  simp

theorem allowed (hNK : N ≤ K) : hidden (trip N K u) N := by
  intro j t
  by_cases h : j < N
  · rw [linkValue,early N K u hNK j h,Circle.coe_one,sub_self,norm_zero,mul_zero]
    unfold amp; positivity
  · have m : amp j ≤ amp N := pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_of_not_gt h)
    have b := norm_sub_le (mismatch (trip N K u t) j : ℂ) 1
    rw [Circle.norm_coe,norm_one] at b
    exact (mul_le_mul_of_nonneg_left b (DeepThought.EnergyTail.pos j).le).trans (by linarith)

theorem waveBill (t : ℕ → unitInterval) (n : ℕ) (ht : Monotone t)
    (h0 : t 0 = 0) (hn : t n = 1) (j : ℕ) :
    bill (wave N K u) t n j ≤ (1+(offset K u j)^2)*(turn N j)^2 := by
  unfold bill
  apply (Finset.sum_le_sum (s:=Finset.range n) (fun i _ =>
    interval (offset K u j) (turn N j) _ _ (ht (Nat.le_succ i)))).trans
  rw [← Finset.sum_mul,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,
    Finset.sum_range_sub (fun i => (t i:ℝ)),Finset.sum_range_sub (fun i => tent (t i)),h0,hn]
  simp [tent]

theorem exactBill (j : ℕ) :
    bill (wave N K u) grid 2 j = (1+(offset K u j)^2)*(turn N j)^2 := by
  rw [splitBill _ _ (valid N K u)]
  change (((1:ℝ)+offset K u j*tent 1)*turn N j)^2 +
    (2*((1/2+offset K u j*tent mid)*turn N j)- (1+offset K u j*tent 1)*turn N j)^2 = _
  rw [show tent 1 = 0 by simp [tent],show tent mid = 1/2 by norm_num [tent,mid]]
  ring

theorem sameHead (v : ℕ → Bool) (j : ℕ) (hj : j ≤ K) (t : unitInterval) :
    trip N K u t j = trip N K v t j := by
  have z (b : ℕ → Bool) : offset K b j = 0 := by
    unfold offset; split <;> first | omega | rfl
  apply Subtype.ext
  change (Circle.exp (((t:ℝ)+offset K u j*tent t)*turn N j) : ℂ) =
    (Circle.exp (((t:ℝ)+offset K v j*tent t)*turn N j) : ℂ)
  rw [z,z]

theorem timing (h : N ≤ K) (k : ℕ) (t : unitInterval) :
    mismatch (trip N K u t) (K+2*k) = -1 ↔ (t:ℝ) = if u k then (1/3:ℝ) else 2/3 := by
  have a : offset K u (K+2*k) = 0 := by
    unfold offset; split <;> first | omega | rfl
  have b : offset K u (K+2*k+1) = if u k then 3/8 else -3/8 := by
    unfold offset
    rw [ite_eq_left (by omega),show (K+2*k+1-K)/2 = k by omega]
  have e : mismatch (trip N K u t) (K+2*k) =
      Circle.exp (-2*Real.pi*((t:ℝ)+(if u k then 1/2 else -1/2)*tent t)) := by
    rw [ratio,a,b]
    unfold turn
    rw [Nat.sub_eq_zero_of_le (by omega : N ≤ K+2*k),
      Nat.sub_eq_zero_of_le (by omega : N ≤ K+2*k+1)]
    split <;> congr 1 <;> ring
  rw [e]
  have lo : 0 ≤ (t:ℝ) := t.property.1
  have hi : (t:ℝ) ≤ 1 := t.property.2
  unfold tent
  rw [min_def]
  split_ifs <;> rw [half _ (by linarith) (by linarith)] <;>
    constructor <;> intro eq <;> linarith

def factor (K j : ℕ) : ℝ := if K ≤ j ∧ (j-K)%2 = 1 then (3/8:ℝ)^2 else 0

theorem offsetSq (j : ℕ) : (offset K u j)^2 = factor K j := by
  unfold offset factor
  split_ifs <;> norm_num

variable (w : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j) (sw : Summable w)

def surcharge (j : ℕ) := price w N j * factor K j

include hw in
theorem bounds (j : ℕ) : 0 ≤ surcharge N K w j ∧ surcharge N K w j ≤ price w N j := by
  have m : 0 ≤ price w N j := mul_nonneg (hw _) (sq_nonneg _)
  exact ⟨mul_nonneg m (by unfold factor; split <;> norm_num),
    mul_le_of_le_one_right m (by unfold factor; split <;> norm_num)⟩

include hw sw

theorem finiteExtra : Summable (surcharge N K w) :=
  Summable.of_nonneg_of_le (fun j => (bounds N K w hw j).1)
    (fun j => (bounds N K w hw j).2) (finitePrice w hw sw N)

theorem exactCost : IsLeast {A : ℝ | capped w (wave N K u) A}
    ((∑' j, price w N j) + ∑' j, surcharge N K w j) := by
  have p := finitePrice w hw sw N
  have q := finiteExtra N K w hw sw
  have both := p.add q
  rw [← p.tsum_add q]
  have eq (j : ℕ) : w j * ((1+(offset K u j)^2)*(turn N j)^2) =
      price w N j + surcharge N K w j := by
    rw [offsetSq]; unfold surcharge price; ring
  constructor
  · intro t n ht h0 hn F
    apply le_trans _ (Summable.sum_le_tsum F (fun j _ =>
      add_nonneg (mul_nonneg (hw j) (sq_nonneg (turn N j))) (bounds N K w hw j).1) both)
    apply Finset.sum_le_sum
    intro j _
    exact (mul_le_mul_of_nonneg_left (waveBill N K u t n ht h0 hn j) (hw j)).trans_eq (eq j)
  · intro A hA
    apply both.tsum_le_of_sum_le
    intro F
    have mono : Monotone grid := by
      apply monotone_nat_of_le_succ
      rintro (_|(_|i))
      · exact show (0:unitInterval) ≤ mid from mid.property.1
      · exact show mid ≤ (1:unitInterval) from mid.property.2
      · exact le_rfl
    apply le_trans _ (hA grid 2 mono rfl rfl F)
    apply Finset.sum_le_sum
    intro j _
    rw [exactBill,eq]

theorem arbitrary (M : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ K ≥ max N M, (∑' j, surcharge N K w j) < ε := by
  obtain ⟨L,hL,h⟩ := ((eventually_ge_atTop (max N M)).and
    ((tendsto_sum_nat_add (price w N)).eventually (gt_mem_nhds he))).exists
  refine ⟨L,hL,?_⟩
  have q := finiteExtra N L w hw sw
  have z : ∑ j ∈ Finset.range L, surcharge N L w j = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    simp [surcharge,factor,not_le.mpr (Finset.mem_range.mp hj)]
  rw [← q.sum_add_tsum_nat_add L,z,zero_add]
  apply lt_of_le_of_lt _ h
  exact Summable.tsum_le_tsum (fun j => (bounds N L w hw (j+L)).2)
    ((summable_nat_add_iff L).mpr q) ((summable_nat_add_iff L).mpr (finitePrice w hw sw N))

end
end DeepThought.TimingCode
