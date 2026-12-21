import ParityThermal
namespace DeepThought.ParityMotion
open DeepThought.RankParity DeepThought.ParityEnergy Real
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {C : Finset (I → Bool)}

def mass (C : Finset (I → Bool)) (A : Finset I) (β : ℝ) (x : I → Bool) (b : Bool) :=
  exp (-β * ∑ j, cost C A b j x)

-- Conditional on all visible coordinates except i, order the two rows
-- by validity and the two columns by agreement with the valid state.
theorem square (h : Detects C) (full : 2*C.card = Fintype.card (I → Bool))
    (A : Finset I) (β : ℝ) (i : I) (x : I → Bool) (hx : x ∈ C) :
    ∃ b, mass C A β x b = 1 ∧ mass C A β x (!b) = exp (-β)^2 ∧
      ∀ c, mass C A β (RankParity.flip i x) c = exp (-β) := by
  have invalid (y : I → Bool) (hy : y ∉ C) (c : Bool) : mass C A β y c = exp (-β) := by
    have u := mt (splitRule h full A y).mpr hy
    by_cases a : part Aᶜ y ∈ C <;>
      by_cases b : (A.filter (fun j => y j = true)).card % 2 = 0 <;>
      cases c <;> simp [mass,cost,a,b] at u ⊢
  have e : exp (-(β*2)) = exp (-β)^2 := by
    rw [← neg_mul,mul_two,exp_add,pow_two]
  have r := (splitRule h full A x).mp hx
  refine ⟨decide (part Aᶜ x ∈ C),?_,?_,invalid _ (h i x hx)⟩
  all_goals
    by_cases a : part Aᶜ x ∈ C <;> simp [mass,cost,← r,a,e]

-- For weights x,y the heat bath redraws the row with probabilities
-- x/(x+y), y/(x+y), independently of the previous row.
def flux (x y : ℝ) := x * (y/(x+y)) + y * (x/(x+y))

theorem detailed (x y : ℝ) : x * (y/(x+y)) = y * (x/(x+y)) := by ring

theorem invariant {x y : ℝ} (a : 0 < x) (b : 0 < y) :
    x * (x/(x+y)) + y * (x/(x+y)) = x ∧
    x * (y/(x+y)) + y * (y/(x+y)) = y := by
  constructor <;> field_simp

def held (q : ℝ) := (flux 1 q + flux (q^2) q) / (1 + q^2 + 2*q)
def joint (q : ℝ) := flux (1+q^2) (2*q) / (1 + q^2 + 2*q)

theorem rates {q : ℝ} (hq : 0 < q) :
    held q = 2*q/(1+q)^2 ∧ joint q = 4*q*(1+q^2)/(1+q)^4 := by
  have a : q^2+q = q*(1+q) := by ring
  have b : 1+q^2+2*q = (1+q)^2 := by ring
  unfold held joint flux
  rw [a,b]
  constructor <;> field_simp <;> ring

theorem gap {q : ℝ} (hq : 0 < q) :
    joint q - held q = 2*q*(1-q)^2/(1+q)^4 := by
  rw [(rates hq).1,(rates hq).2]
  field_simp
  ring

theorem examples :
    held (exp 0) = 1/2 ∧ joint (exp 0) = 1/2 ∧
    held (exp (-log 19)) = 19/200 ∧ joint (exp (-log 19)) = 3439/20000 := by
  rw [exp_zero,exp_neg,exp_log (by norm_num : (0:ℝ) < 19)]
  norm_num [held,joint,flux]

def fixedRate (u v : Bool → ℝ) :=
  (∑ b, flux (u b) (v b)) / ((∑ b, u b) + ∑ b, v b)

def jointRate (u v : Bool → ℝ) :=
  flux (∑ b, u b) (∑ b, v b) / ((∑ b, u b) + ∑ b, v b)

theorem fromEnergy (h : Detects C) (full : 2*C.card = Fintype.card (I → Bool))
    (A : Finset I) (β : ℝ) (i : I) (x : I → Bool) (hx : x ∈ C) :
    let u := mass C A β x
    let v := mass C A β (RankParity.flip i x)
    fixedRate u v = held (exp (-β)) ∧ jointRate u v = joint (exp (-β)) := by
  obtain ⟨b,l,r,w⟩ := square h full A β i x hx
  cases b <;> simp only [Bool.not_true,Bool.not_false] at r <;>
    simp [fixedRate,jointRate,held,joint,l,r,w,add_comm,add_left_comm,add_assoc,two_mul]

theorem strictGap {q : ℝ} (hq : 0 < q) (ne : q ≠ 1) : held q < joint q := by
  have p : 0 < (1-q)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm ne))
  rw [← sub_pos,gap hq]
  positivity

-- The visible row-transition kernels coincide if joint updates are thinned.
def activity (q : ℝ) := (1+q)^2 / (2*(1+q^2))

theorem thin {q : ℝ} (hq : 0 < q) :
    0 < activity q ∧ activity q ≤ 1 ∧ activity q * joint q = held q := by
  unfold activity
  refine ⟨by positivity,?_,?_⟩
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (1-q)]
  · rw [(rates hq).1,(rates hq).2]
    field_simp; norm_num

theorem rowMatch {q : ℝ} (hq : 0 < q) :
    activity q * (2*q / (1+q^2+2*q)) = (1*(q/(1+q)) + q^2*(q/(q^2+q)))/(1+q^2) ∧
    activity q * ((1+q^2)/(1+q^2+2*q)) = (q*(1/(1+q)) + q*(q^2/(q^2+q)))/(2*q) := by
  unfold activity
  rw [show 1+q^2+2*q = (1+q)^2 by ring,show q^2+q = q*(1+q) by ring]
  constructor <;> field_simp

-- Two opportunities to refresh the same block. With probability (1-a)^2
-- neither redraws. Otherwise the last redraw sets the final value.
def lagTwo (a change : ℝ) := (1-(1-a)^2)*change

theorem separation {q : ℝ} (hq : 0 < q) (ne : q ≠ 1) :
    lagTwo (activity q) (joint q) - lagTwo 1 (held q) =
      (1-activity q)*held q ∧ 0 < (1-activity q)*held q := by
  obtain ⟨_,_,e⟩ := thin hq
  constructor
  · unfold lagTwo
    linear_combination (2-activity q)*e
  · have a : activity q < 1 := by
      unfold activity
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
    rw [(rates hq).1]
    exact mul_pos (sub_pos.mpr a) (by positivity)
end
end DeepThought.ParityMotion
