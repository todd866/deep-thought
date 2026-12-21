import RecordBlank
namespace DeepThought.RecordControl
open DeepThought.RecordDivergence DeepThought.RecordHold DeepThought.RecordBlank Real Finset
open scoped Classical
noncomputable section
variable {X A : Type} [Fintype X]
variable (Q : X → ℝ) (K : X → X → ℝ) (b : ℝ)

structure Channel : Prop where
  positive : ∀ x y, 0 ≤ K x y
  rows : ∀ x, ∑ y, K x y = 1
  limit : ∀ y, ∑ x, Q x * K x y ≤ b * Q y

theorem transport (k : Channel Q K b) (hq : ∀ x, 0 < Q x) (S T : X → Prop)
    (safe : ∀ x y, S x → 0 < K x y → T y) : mass Q S ≤ b * mass Q T := by
  calc
    _ = ∑ x, ∑ y, Q x * K x y * flag (S x) := by
      unfold mass
      apply sum_congr rfl
      intro x _
      rw [← Finset.sum_mul,← Finset.mul_sum,k.rows,mul_one]
    _ ≤ ∑ x, ∑ y, Q x * K x y * flag (T y) := by
      apply sum_le_sum
      intro x _
      apply sum_le_sum
      intro y _
      rcases (k.positive x y).eq_or_lt with e|e
      · simp [← e]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hq x).le e.le)
      by_cases a : S x
      · simp [flag,a,safe x y a e]
      unfold flag
      split_ifs <;> simp_all
    _ ≤ _ := by
      rw [sum_comm]
      unfold mass
      rw [Finset.mul_sum]
      apply sum_le_sum
      intro y _
      rw [← Finset.sum_mul,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (k.limit y) (by unfold flag; split <;> norm_num)

variable (F : Equiv.Perm X) (R C : X → A) (L : ℕ) (P : X → ℝ)
def Works := ∀ x y, P x ≠ 0 → 0 < K x y →
  (C x = R x ↔ C y = R y) ∧ Holds F R C L y

def size := mass Q (fun x => P x ≠ 0)
def right := mass Q (fun x => P x ≠ 0 ∧ C x = R x)

theorem slots (k : Channel Q K b) (hq : ∀ x, 0 < Q x) (ok : Works K F R C L P) :
    right Q R C P ≤ b * mass Q (Stay F R C L) ∧
    size Q P - right Q R C P ≤ b * mass Q (Change F R C L) := by
  constructor
  · apply transport Q K b k hq
    intro x y a e
    exact ⟨(ok x y a.1 e).2,(ok x y a.1 e).1.mp a.2⟩
  have diff : size Q P - right Q R C P = mass Q (fun x => P x ≠ 0 ∧ C x ≠ R x) := by
    unfold size right mass
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    by_cases a : C x = R x <;> simp [a,flag]
  rw [diff]
  apply transport Q K b k hq
  intro x y a e
  exact ⟨(ok x y a.1 e).2,fun z => a.2 ((ok x y a.1 e).1.mpr z)⟩

theorem price (hp : ∀ x, 0 ≤ P x) (hq : ∀ x, 0 < Q x) (p1 : ∑ x, P x = 1)
    (w : ℝ) (hw : 0 < w) (hb : 0 < b) (cap : w * size Q P ≤ b) :
    log w ≤ KL P Q + log b := by
  have budget : ∑ x, Q x * (flag (P x ≠ 0) * (w/b)) ≤ 1 := by
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul,mul_comm,div_mul_eq_mul_div,div_le_iff₀ hb,one_mul]
    exact cap
  have h := pricing P Q (fun _ => w/b) hp hq p1 (fun _ => div_pos hw hb) budget
  rw [← Finset.sum_mul,p1,one_mul,log_div hw.ne' hb.ne'] at h
  linarith

theorem universal (k : Channel Q K b) (hb : 0 < b) (hq : ∀ x, 0 < Q x)
    (hp : ∀ x, 0 ≤ P x) (p1 : ∑ x, P x = 1) (ok : Works K F R C L P)
    (fixed : ∀ x, R (F x) = R x) (hL : 0 < L) (inv : ∀ x, Q (F x) = Q x)
    (m : ℝ) (hm : 1 ≤ m) (chance : m * mass Q (fun x => C x = R x) = 1)
    (blind : m * right Q R C P = size Q P) :
    log (1 + (m-1)*L) ≤ KL P Q + log b := by
  apply price Q b P hp hq p1 _ (by have := sub_nonneg.mpr hm; positivity) hb
  obtain ⟨u,v⟩ := slots Q K b F R C L P k hq ok
  have a := DeepThought.RecordBlank.capacity F R C L fixed hL Q hq inv
  have s : right Q R C P + L * (size Q P - right Q R C P) ≤
      b * mass Q (fun x => C x = R x) := by
    apply le_trans (add_le_add u (mul_le_mul_of_nonneg_left v (Nat.cast_nonneg L)))
    rw [mul_left_comm (L:ℝ) b,← mul_add]
    exact mul_le_mul_of_nonneg_left a hb.le
  have t := mul_le_mul_of_nonneg_left s (show 0 ≤ m by linarith)
  rw [mul_left_comm m b,chance,mul_one,mul_add,blind,mul_left_comm m (L:ℝ),
      mul_sub,blind] at t
  linarith

theorem bottleneck (k : Channel Q K b) (hb : 0 < b) (hq : ∀ x, 0 < Q x)
    (hp : ∀ x, 0 ≤ P x) (p1 : ∑ x, P x = 1) (ok : Works K F R C L P)
    (m w : ℝ) (hm : 1 < m) (hw : 0 < w) (blind : m * right Q R C P = size Q P)
    (scarce : w * (m * mass Q (Change F R C L)) ≤ m-1) :
    log w ≤ KL P Q + log b := by
  apply price Q b P hp hq p1 w hw hb
  have h := (slots Q K b F R C L P k hq ok).2
  have e := mul_le_mul_of_nonneg_left h (show 0 ≤ m by linarith)
  rw [mul_sub,blind,mul_left_comm m b] at e
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hm)
  calc
    _ = w * (m * size Q P - size Q P) := by ring
    _ ≤ w * (b * (m * mass Q (Change F R C L))) :=
      mul_le_mul_of_nonneg_left e hw.le
    _ ≤ _ := by
      rw [mul_left_comm w b,mul_comm (m-1)]
      exact mul_le_mul_of_nonneg_left scarce hb.le

theorem permutation (U : Equiv.Perm X) (pres : ∀ x, Q (U x) = Q x) :
    Channel Q (fun x y => flag (U x = y)) 1 := by
  constructor
  · intro x y; unfold flag; split <;> norm_num
  · intro x; simp [flag]
  intro y
  have e (x : X) : Q x * flag (U x = y) = Q (U x) * flag (U x = y) := by rw [pres]
  simp_rw [e]
  rw [Equiv.sum_comp U (fun z => Q z * flag (z = y))]
  simp [flag]

end
end DeepThought.RecordControl
