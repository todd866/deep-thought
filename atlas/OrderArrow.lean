import RecordOrder
import RecordDivergence
namespace DeepThought.OrderArrow
open DeepThought.RecordOrder DeepThought.RecordDivergence Real
noncomputable section
abbrev Hist (I : Type) := Bool × (I → ZMod 2)
variable {I : Type}
def rev (x : Hist I) : Hist I := (!x.1,x.2)
def earlier [LinearOrder I] (x : Hist I) (a b : Label I) :=
  if x.1 then Before x.2 b a else Before x.2 a b

theorem reversal [LinearOrder I] (x : Hist I) (a b : Label I) :
    earlier (rev x) a b ↔ earlier x b a := by
  cases h : x.1 <;> simp [rev,earlier,h]

theorem decode [LinearOrder I] (i j : I) (lt : i < j) (x y : Hist I)
    (same : ∀ a b, earlier x a b ↔ earlier y a b) : x = y := by
  have d := same (i,0) (j,0)
  obtain ⟨c,u⟩ := x
  obtain ⟨b,v⟩ := y
  have cb : c = b := by
    cases c <;> cases b <;>
      simp [earlier,Before,lt,not_lt.mpr lt.le,lt.ne,Ne.symm lt.ne] at d ⊢
  subst b
  refine Prod.ext rfl ?_
  apply fullRead
  intro a _ z _
  cases c
  · exact same a z
  · exact same z a

variable [Fintype I] [LinearOrder I]
def bit (x : Hist I) := decide ((∑ i, x.2 i) = 1) ^^ x.1
def weight (p : ℝ) (b : Bool) := if b then p else 1-p
def scale (I : Type) [Fintype I] [LinearOrder I] : ℝ := 1 / Fintype.card (I → ZMod 2)
def law (p : ℝ) (x : Hist I) := scale I * weight p (bit x)

omit [LinearOrder I] in
theorem reverseBit (x : Hist I) : bit (rev x) = !bit x := by
  simp [rev,bit]
  rfl

theorem bitSum (g : Bool → ℝ) :
    ∑ x : Hist I, scale I * g (bit x) = g true + g false := by
  have each (u : I → ZMod 2) :
      ∑ b : Bool, scale I * g (bit (b,u)) = scale I * (g true + g false) := by
    simp only [Fintype.sum_bool,bit]
    cases decide ((∑ i, u i) = 1) <;> simp <;> ring
  rw [Fintype.sum_prod_type_right]
  simp_rw [each]
  have hn : (Fintype.card (I → ZMod 2) : ℝ) ≠ 0 := by positivity
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  unfold scale
  field_simp

theorem normalized (p : ℝ) : ∑ x : Hist I, law p x = 1 := by
  unfold law
  rw [bitSum]
  simp [weight]

theorem flipBit (i : I) (b : Bool) (u : I → ZMod 2) :
    bit (b,toggle i u) = !bit (b,u) := by
  simp only [bit,flipSum]
  generalize (∑ j, u j) = z
  have e : ∀ y : ZMod 2, decide (y+1 = 1) = !decide (y = 1) := by decide
  rw [e]
  simp

theorem blind (D : Set (Label I)) (proper : D ≠ Set.univ)
    (p : ℝ) (score : Hist I → ℝ)
    (localView : ∀ x y, (∀ a ∈ D, ∀ b ∈ D, earlier x a b ↔ earlier y a b) → score x = score y) :
    ∑ x, law p x * score x = ∑ x, law p (rev x) * score x := by
  obtain ⟨a,h⟩ := Set.nonempty_compl.mpr proper
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  rw [← Equiv.sum_comp (toggle a.1) (fun u => law p (b,u) * score (b,u))]
  apply Finset.sum_congr rfl
  intro u _
  have eq : score (b,u) = score (b,toggle a.1 u) := by
    apply localView
    intro j hj k hk
    have e := unseenFlip D a h u
    cases b
    · exact e j hj k hk
    · exact e k hk j hj
  simp only [law,reverseBit,flipBit,eq]

theorem reduction (p q : ℝ) :
    KL (law p : Hist I → ℝ) (law q) = term p q + term (1-p) (1-q) := by
  let g := fun b => term (weight p b) (weight q b)
  have hn : scale I ≠ 0 := by unfold scale; positivity
  have e (x : Hist I) : term (law p x) (law q x) = scale I * g (bit x) := by
    unfold law g term
    rw [mul_div_mul_left _ _ hn,mul_assoc]
  unfold KL
  simp_rw [e]
  rw [bitSum]
  simp [g,weight]

theorem arrow (p : ℝ) (lo : 0 < p) (hi : p < 1) :
    KL (law p : Hist I → ℝ) (fun x => law p (rev x)) =
      (2*p-1) * log (p / (1-p)) := by
  have e : (fun x : Hist I => law p (rev x)) = law (1-p) := by
    funext x
    simp only [law,reverseBit]
    cases bit x <;> simp [weight]
  rw [e,reduction,sub_sub_cancel]
  have h : 1-p ≠ 0 := by linarith
  unfold term
  rw [Real.log_div lo.ne' h,Real.log_div h lo.ne']
  ring

theorem bitBudget (p : ℝ) (lo : 0 < p) (hi : p < 1) :
    KL (law p : Hist I → ℝ) (law (1/2)) ≤ log 2 := by
  rw [reduction]
  have a := Real.log_nonpos lo.le hi.le
  have h : 0 < 1-p := by linarith
  have b := Real.log_nonpos h.le (by linarith)
  unfold term
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num,Real.log_div lo.ne' (by norm_num),
    Real.log_div h.ne' (by norm_num),Real.log_div (by norm_num : (1:ℝ) ≠ 0) (by norm_num),Real.log_one]
  nlinarith [mul_nonpos_of_nonneg_of_nonpos lo.le a, mul_nonpos_of_nonneg_of_nonpos h.le b]

theorem positive (p : ℝ) (lo : 0 < p) (hi : p < 1) (x : Hist I) : 0 < law p x := by
  have a : 0 < 1-p := by linarith
  unfold law scale weight
  split <;> positivity

theorem bitMass (p : ℝ) :
    ∑ x : Hist I, (if bit x then law p x else 0) = p := by
  have e (x : Hist I) : (if bit x then law p x else 0) =
      scale I * (if bit x then p else 0) := by
    cases a : bit x <;> simp [law,a,weight]
  simp_rw [e]
  simpa using bitSum (I := I) (fun b => if b then p else 0)

theorem noSignal (D : Set (Label I)) (proper : D ≠ Set.univ)
    (p : ℝ) (score : Hist I → ℝ)
    (localView : ∀ x y, (∀ a ∈ D, ∀ b ∈ D, earlier x a b ↔ earlier y a b) → score x = score y) :
    ∑ x, law p x * score x = ∑ x, law (1/2) x * score x := by
  have e (x : Hist I) : law p x * score x + law p (rev x) * score x =
      2 * (law (1/2) x * score x) := by
    simp only [law,reverseBit]
    cases bit x <;> simp [weight] <;> ring
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => e x)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← blind D proper p score localView] at h
  linarith

theorem unbounded (M : ℝ) (hm : 0 ≤ M) :
    ∃ p : ℝ, 0 < p ∧ p < 1 ∧ KL (law p : Hist I → ℝ) (law (1/2)) ≤ log 2 ∧
      M < KL (law p : Hist I → ℝ) (fun x => law p (rev x)) := by
  let a := exp (2*M + 2)
  have big : 3 ≤ a := by unfold a; linarith [Real.add_one_le_exp (2*M+2)]
  have pos : 0 < a := by linarith
  let p := a / (1+a)
  have d : 0 < 1+a := by linarith
  have lo : 0 < p := div_pos pos d
  have hi : p < 1 := (div_lt_one d).mpr (by linarith)
  refine ⟨p,lo,hi,bitBudget p lo hi,?_⟩
  have odds : p/(1-p) = a := by
    rw [div_eq_iff (by linarith : 1-p ≠ 0)]
    unfold p
    field_simp
    ring
  have quarter : 3/4 ≤ p := (le_div_iff₀ d).mpr (by linarith)
  rw [arrow p lo hi,odds,Real.log_exp]
  nlinarith

end
end DeepThought.OrderArrow
