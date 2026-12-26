import Mathlib
namespace DeepThought.TowerJoint
open Finset DeepThought.TowerTolerance
noncomputable section

theorem cell (a z r c m n e : ℝ) (ha : 0 ≤ a) (hz : 0 ≤ z)
    (hr : z ≤ r) (hc : z ≤ c) (hm : 0 ≤ m) (hn : 0 ≤ n)
    (he : 0 ≤ e) (bound : z ≤ e*m*n) :
    3*a^2*z ≤ e*r*c + a^3*(z/r*m + z/c*n) := by
  rcases hz.eq_or_lt with h|h
  · subst z
    simp
    exact mul_nonneg (mul_nonneg he hr) hc
  have hp := h.trans_le bound
  have mr : 0 < m := lt_of_le_of_ne hm (by rintro rfl; simp at hp)
  have nr : 0 < n := lt_of_le_of_ne hn (by rintro rfl; simp at hp)
  have rp := h.trans_le hr
  have cp := h.trans_le hc
  have u : 0 < r/m := by positivity
  have v : 0 < c/n := by positivity
  have t := edge (r/m) (c/n) a u.le v.le ha
  have s : 3*a^2 ≤ (r/m)*(c/n) + a^3*(m/r+n/c) := by
    apply le_of_mul_le_mul_right _ (mul_pos u v)
    rw [show ((r/m)*(c/n) + a^3*(m/r+n/c)) * (r/m*(c/n)) =
      (r/m*(c/n))^2 + a^3*(r/m+c/n) by field_simp; ring]
    linarith
  have k : z*(r/m)*(c/n) ≤ e*r*c := by
    calc
      _ ≤ e*m*n*(r/m)*(c/n) := by gcongr
      _ = _ := by field_simp
  rw [show z/r*m = z*(m/r) by ring, show z/c*n = z*(n/c) by ring]
  linarith [mul_le_mul_of_nonneg_left s hz]

variable {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I]
abbrev Mat (X Y : Type*) := X → Y → ℝ
def row (R : Mat X Y) (x : X) := ∑ y, R x y
def col (R : Mat X Y) (y : Y) := ∑ x, R x y
def mass (R : Mat X Y) := ∑ x, row R x

theorem charge (z : X → ℝ) (m : ℝ) (hm : 0 ≤ m) :
    ∑ x, z x / (∑ y, z y) * m ≤ m := by
  rw [← sum_mul, ← sum_div]
  by_cases h : ∑ y, z y = 0
  · simpa [h] using hm
  simp [div_self h]

theorem component (R E : Mat X Y) (m : X → ℝ) (n : Y → ℝ)
    (hm : ∀ x, 0 ≤ m x) (hn : ∀ y, 0 ≤ n y)
    (sm : ∑ x, m x = 1) (sn : ∑ y, n y = 1)
    (he : ∀ x y, 0 ≤ E x y) (hr : ∀ x y, 0 ≤ R x y)
    (le : ∀ x y, R x y ≤ E x y*m x*n y) :
    mass R ^ 3 ≤ ∑ x, ∑ y, E x y * row R x * col R y := by
  let a := mass R
  have ha : 0 ≤ a := sum_nonneg fun x _ => sum_nonneg fun y _ => hr x y
  have h := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := univ) fun y _ =>
    cell a (R x y) (row R x) (col R y) (m x) (n y) (E x y) ha (hr x y)
      (single_le_sum (f := R x) (fun i _ => hr x i) (mem_univ y))
      (single_le_sum (f := fun i => R i y) (fun i _ => hr i y) (mem_univ x))
      (hm x) (hn y) (he x y) (le x y)
  have u : (∑ x, ∑ y, R x y / row R x * m x) ≤ 1 :=
    (sum_le_sum fun x _ => charge (R x) _ (hm x)).trans_eq sm
  have v : (∑ x, ∑ y, R x y / col R y * n y) ≤ 1 := by
    rw [sum_comm]
    exact (sum_le_sum fun y _ => charge (fun x => R x y) _ (hn y)).trans_eq sn
  simp only [sum_add_distrib, ← mul_sum] at h
  have eq : ∑ x, ∑ y, R x y = a := rfl
  rw [eq] at h
  change a^3 ≤ _
  linarith [mul_le_mul_of_nonneg_left u (pow_nonneg ha 3),
    mul_le_mul_of_nonneg_left v (pow_nonneg ha 3)]

def mix (w : I → ℝ) (R : I → Mat X Y) : Mat X Y :=
  fun x y => ∑ i, w i * R i x y

theorem collect (w : I → ℝ) (R : I → Mat X Y) (E P : Mat X Y)
    (hw : ∀ i, 0 ≤ w i) (hr : ∀ i x y, 0 ≤ R i x y) (he : ∀ x y, 0 ≤ E x y)
    (le : ∀ x y, mix w R x y ≤ P x y) :
    (∑ i, w i ^ 2 * ∑ x, ∑ y, E x y * row (R i) x * col (R i) y) ≤
      ∑ x, ∑ y, E x y * row P x * col P y := by
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  rw [sum_comm]
  apply sum_le_sum
  intro y _
  have a : (∑ i, w i * row (R i) x) ≤ row P x := by
    simp only [row, mul_sum]
    rw [sum_comm]
    exact sum_le_sum fun j _ => le x j
  have b : (∑ i, w i * col (R i) y) ≤ col P y := by
    simp only [col, mul_sum]
    rw [sum_comm]
    exact sum_le_sum fun j _ => le j y
  have pos (i : I) : 0 ≤ w i * row (R i) x :=
    mul_nonneg (hw i) (sum_nonneg fun j _ => hr i x j)
  have nz (i : I) : 0 ≤ w i * col (R i) y :=
    mul_nonneg (hw i) (sum_nonneg fun j _ => hr i j y)
  calc
    _ ≤ ∑ i, (w i * row (R i) x) * (E x y * col P y) := by
      apply sum_le_sum
      intro i _
      have k := (single_le_sum (f := fun j => w j * col (R j) y)
        (fun j _ => nz j) (mem_univ i)).trans b
      linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k (he x y)) (pos i)]
    _ ≤ _ := by
      rw [← sum_mul]
      have h := (sum_nonneg (s := univ) fun i _ => nz i).trans b
      linarith only [mul_le_mul_of_nonneg_right a (mul_nonneg (he x y) h)]

def retain (p q e : ℝ) := e * min p q / q

theorem thin (p q e : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (he : 0 ≤ e) (eu : e ≤ 1) :
    0 ≤ retain p q e ∧ retain p q e ≤ e ∧ retain p q e * q ≤ p ∧
    e*p - max 0 (p-q) ≤ retain p q e * q := by
  unfold retain
  rcases hq.eq_or_lt with h|h
  · subst q
    simp only [div_zero, zero_mul, sub_zero, max_eq_right hp]
    exact ⟨le_rfl, he, hp, by nlinarith⟩
  rw [div_mul_cancel₀ _ h.ne', div_le_iff₀ h]
  refine ⟨by positivity, mul_le_mul_of_nonneg_left (min_le_right _ _) he, ?_, ?_⟩
  · exact (mul_le_of_le_one_left (le_min hp h.le) eu).trans (min_le_left _ _)
  · rcases le_total p q with l|l
    · rw [min_eq_left l]; exact sub_le_self _ (le_max_left _ _)
    · rw [min_eq_right l, max_eq_right (sub_nonneg.mpr l)]
      nlinarith

def loss (P Q : Mat X Y) := ∑ x, ∑ y, max 0 (P x y - Q x y)

theorem robust (w : I → ℝ) (m : I → X → ℝ) (n : I → Y → ℝ)
    (P Q E : Mat X Y) (ε : ℝ)
    (hw : ∀ i, 0 ≤ w i) (sw : ∑ i, w i = 1)
    (hm : ∀ i x, 0 ≤ m i x) (hn : ∀ i y, 0 ≤ n i y)
    (sm : ∀ i, ∑ x, m i x = 1) (sn : ∀ i, ∑ y, n i y = 1)
    (model : ∀ x y, Q x y = ∑ i, w i * (m i x * n i y))
    (hp : ∀ x y, 0 ≤ P x y) (he : ∀ x y, 0 ≤ E x y)
    (eu : ∀ x y, E x y ≤ 1) (err : loss P Q ≤ ε) :
    (max 0 ((∑ x, ∑ y, E x y * P x y) - ε))^3 ≤
      (Fintype.card I : ℝ) * ∑ x, ∑ y, E x y * row P x * col P y := by
  have hq (x : X) (y : Y) : 0 ≤ Q x y := by
    rw [model]
    exact sum_nonneg fun i _ => mul_nonneg (hw i) (mul_nonneg (hm i x) (hn i y))
  let f := fun x y => retain (P x y) (Q x y) (E x y)
  have t (x : X) (y : Y) := thin _ _ _ (hp x y) (hq x y) (he x y) (eu x y)
  let R : I → Mat X Y := fun i x y => f x y * m i x * n i y
  have hr (i : I) (x : X) (y : Y) : 0 ≤ R i x y :=
    mul_nonneg (mul_nonneg (t x y).1 (hm i x)) (hn i y)
  have eq (x : X) (y : Y) : mix w R x y = f x y * Q x y := by
    rw [model, mul_sum]
    unfold mix
    apply sum_congr rfl
    intro i _
    dsimp [R]
    ring
  have le (x : X) (y : Y) : mix w R x y ≤ P x y := by
    rw [eq]
    exact (t x y).2.2.1
  let a := fun i => mass (R i)
  have pos (i : I) : 0 ≤ a i := sum_nonneg fun x _ => sum_nonneg fun y _ => hr i x y
  have total : (∑ i, w i * a i) = ∑ x, ∑ y, mix w R x y := by
    simp only [a, mass, row, mix, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  have lo : (∑ x, ∑ y, E x y * P x y) - loss P Q ≤ ∑ i, w i * a i := by
    rw [total]
    simp only [loss, ← sum_sub_distrib]
    exact sum_le_sum fun x _ => sum_le_sum fun y _ =>
      (t x y).2.2.2.trans_eq (eq x y).symm
  calc
    _ ≤ (∑ i, w i * a i)^3 := by
      apply pow_le_pow_left₀ (le_max_left _ _)
      exact max_le (sum_nonneg fun i _ => mul_nonneg (hw i) (pos i))
        ((sub_le_sub_left err _).trans lo)
    _ ≤ _ := (aggregate w a hw pos sw _ rfl).trans (mul_le_mul_of_nonneg_left
      (le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (component (R i) E (m i) (n i) (hm i) (hn i) (sm i) (sn i) he (hr i)
          (fun x y => mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (t x y).2.1 (hm i x)) (hn i y)))
        (sq_nonneg (w i))) (collect w R E P hw hr he le)) (by positivity))

theorem totalVariation (P Q : Mat X Y) (hp : mass P = 1) (hq : mass Q = 1) :
    loss P Q = (∑ x, ∑ y, |P x y - Q x y|) / 2 := by
  have e (p q : ℝ) : 2 * max 0 (p-q) = |p-q| + (p-q) := by
    rcases le_total p q with h|h
    · rw [max_eq_left (by linarith), abs_of_nonpos (by linarith)]
      ring
    · rw [max_eq_right (by linarith), abs_of_nonneg (by linarith)]
      ring
  have h := sum_congr (s₁ := univ) rfl fun x _ =>
    sum_congr (s₁ := univ) rfl fun y _ => e (P x y) (Q x y)
  simp only [← mul_sum, sum_add_distrib, sum_sub_distrib] at h
  unfold mass row at hp hq
  unfold loss
  linarith
end
end DeepThought.TowerJoint
