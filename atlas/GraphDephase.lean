import Mathlib

namespace DeepThought.GraphDephase
noncomputable section
variable {V E : Type*} [Fintype E] (l r : E → V) (w : E → ℝ)
abbrev Word (V : Type*) := V → Bool

def value (x : Word V) (i : V) : ℝ := if x i then 1 else 0
def delta (x y : Word V) (i : V) := value x i - value y i
def rate (x y : Word V) :=
  ∑ e : E, w e * |delta x y (l e) - delta x y (r e)|
def cut (s : Word V) :=
  ∑ e : E, if s (l e) = s (r e) then 0 else w e
def split (s : Word V) := ∃ i j, s i ≠ s j
def varies (x y : Word V) := ∃ i j, delta x y i ≠ delta x y j

theorem fixed (x y : Word V) :
    ¬ varies x y ↔ x = y ∨
      (x = (fun _ => false) ∧ y = (fun _ => true)) ∨
      (x = (fun _ => true) ∧ y = (fun _ => false)) := by
  constructor
  · intro h
    by_cases a : x = y
    · exact Or.inl a
    obtain ⟨i,hi⟩ := Function.ne_iff.mp a
    have eq (j : V) : delta x y i = delta x y j := by
      by_contra b; exact h ⟨i,j,b⟩
    have both (j : V) : x j = x i ∧ y j = y i := by
      have e := eq j
      unfold delta value at e
      revert hi e
      cases x i <;> cases y i <;> cases x j <;> cases y j <;> norm_num
    have hx : x = fun _ => x i := funext fun j => (both j).1
    have hy : y = fun _ => y i := funext fun j => (both j).2
    right
    cases p : x i <;> cases q : y i <;> simp [p,q] at hi hx hy <;> simp [hx,hy]
  rintro (rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp [varies,delta,value]

theorem realizes (s : Word V) :
    rate l r w s (fun _ => false) = cut l r w s := by
  apply Finset.sum_congr rfl
  intro e _
  unfold delta value
  cases s (l e) <;> cases s (r e) <;> simp

theorem crossing (x y : Word V) (i j : V) (h : delta x y i ≠ delta x y j) :
    (1 : ℝ) ≤ |delta x y i - delta x y j| := by
  unfold delta value at *
  revert h
  cases x i <;> cases y i <;> cases x j <;> cases y j <;> norm_num

theorem cheaper (pos : ∀ e, 0 ≤ w e) (x y : Word V) (h : varies x y) :
    ∃ s, split s ∧ cut l r w s ≤ rate l r w x y := by
  classical
  obtain ⟨i,j,d⟩ := h
  let s := fun k => decide (delta x y i = delta x y k)
  refine ⟨s,⟨i,j,by simp [s,d]⟩,?_⟩
  apply Finset.sum_le_sum
  intro e _
  split_ifs with a
  · exact mul_nonneg (pos e) (abs_nonneg _)
  have z : delta x y (l e) ≠ delta x y (r e) := by
    intro eq; apply a; simp only [s,eq]
  exact le_mul_of_one_le_right (pos e) (crossing x y _ _ z)

theorem gap (pos : ∀ e, 0 ≤ w e) (b : ℝ) :
    (∀ s, split s → b ≤ cut l r w s) ↔
    (∀ x y, varies x y → b ≤ rate l r w x y) := by
  constructor
  · intro c x y h
    obtain ⟨s,a,z⟩ := cheaper l r w pos x y h
    exact (c s a).trans z
  intro c s h
  rw [← realizes]
  apply c
  obtain ⟨i,j,d⟩ := h
  refine ⟨i,j,?_⟩
  unfold delta value
  revert d
  cases s i <;> cases s j <;> norm_num

def damp (t : ℝ) (x y : Word V) := Real.exp (-rate l r w x y * t)

theorem decay (pos : ∀ e, 0 ≤ w e) {b : ℝ} (c : ∀ s, split s → b ≤ cut l r w s)
    (x y : Word V) (h : varies x y) {t : ℝ} (ht : 0 ≤ t) :
    damp l r w t x y ≤ Real.exp (-b*t) := by
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right (neg_le_neg ((gap l r w pos b).mp c x y h)) ht

theorem preserved (x y : Word V) (h : ¬ varies x y) (t : ℝ) :
    damp l r w t x y = 1 := by
  have z : rate l r w x y = 0 := by
    apply Finset.sum_eq_zero
    intro e _
    have a : delta x y (l e) = delta x y (r e) := by
      by_contra n; exact h ⟨_,_,n⟩
    simp [a]
  simp [damp,z]

theorem kick (x y : Word V) (i j : V) :
    1 - Real.cos ((delta x y i - delta x y j) * (Real.pi / 2)) =
      |delta x y i - delta x y j| := by
  have h : (2:ℝ) * (Real.pi / 2) = Real.pi := by ring
  have z : (-2:ℝ) * (Real.pi / 2) = -Real.pi := by ring
  unfold delta value
  cases x i <;> cases y i <;> cases x j <;> cases y j <;>
    norm_num [h,z,Real.cos_neg,Real.cos_pi_div_two]

def frozen (x y : Word V) (a b : ℝ) := Real.exp (-rate l r w x y * |a+b|)
def renewed (x y : Word V) (a b : ℝ) := Real.exp (-rate l r w x y * (|a|+|b|))

theorem same_signal (x y : Word V) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    frozen l r w x y a b = renewed l r w x y a b := by
  simp [frozen,renewed,abs_of_nonneg ha,abs_of_nonneg hb,abs_of_nonneg (add_nonneg ha hb)]

theorem echo (x y : Word V) (t : ℝ) :
    frozen l r w x y t (-t) = 1 ∧
    renewed l r w x y t (-t) = damp l r w (2*|t|) x y := by
  simp [frozen,renewed,damp,two_mul]

theorem separates (x y : Word V) (p : 0 < rate l r w x y) {t : ℝ} (ht : 0 < t) :
    renewed l r w x y t (-t) < frozen l r w x y t (-t) := by
  rw [(echo l r w x y t).1,(echo l r w x y t).2,damp,Real.exp_lt_one_iff]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos p) (by positivity)

def flip (x : Word V) : Word V := fun i => !(x i)

theorem parity_rate (x : Word V) :
    rate l r w x (flip x) = 2 * cut l r w x := by
  unfold rate cut
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  unfold delta value flip
  cases x (l e) <;> cases x (r e) <;> norm_num <;> ring

theorem parity_decay {b : ℝ} (c : ∀ s, split s → b ≤ cut l r w s)
    (x : Word V) (h : split x) {t : ℝ} (ht : 0 ≤ t) :
    damp l r w t x (flip x) ≤ Real.exp (-(2*b)*t) := by
  rw [damp,parity_rate]
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_right _ ht
  linarith [c x h]

theorem read_error {ι : Type*} [Fintype ι] {b t : ℝ} (ht : 0 ≤ t)
    (c : ∀ s, split s → b ≤ cut l r w s)
    (x : ι → Word V) (h : ∀ i, split (x i)) (amp : ι → ℝ)
    (mass : ∑ i, |amp i| ≤ 1) :
    |∑ i, amp i * damp l r w t (x i) (flip (x i))| ≤ Real.exp (-(2*b)*t) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, |amp i| * Real.exp (-(2*b)*t) := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul,abs_of_pos (show 0 < damp l r w t (x i) (flip (x i)) from Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (parity_decay l r w c _ (h i) ht) (abs_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left (Real.exp_pos _).le mass
end
end DeepThought.GraphDephase
